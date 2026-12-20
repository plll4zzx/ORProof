"""Conditional equalities, forged row combinations and separately frozen search."""
from copy import deepcopy
from importlib.util import find_spec
import os
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless
from unittest.mock import patch

from core.math import Diagnostic, load
from core.synthesis.face import derive, select, verify
from core.synthesis.branch_search import feedback
from formal import face, kernel
from frontends import branch_trial, face_trial
from frontends.mps import PILOT, read_file, registered
from tests.test_branch_bound import RAW, SOLVER
from tests.test_branch_trial import EX, trial, view


def fixture(j=1, sign=1, rhs=1):
    a = [3*int(k == j) for k in range(4)]
    model = dict(direction="minimize" if sign == 1 else "maximize", objective=[sign*c for c in a],
                 rows=[(a, "ge", rhs)], attempts=4)
    leaf = dict(path="", intervals=[[0, 2]]*4, weights=[1], price=False,
                cuts=list(range(4)), needed=dict(value=5), current=dict(value=1))
    model["leaves"] = [leaf]
    return model, leaf


class Algebra(TestCase):
    def test_permutation_reverse_and_conditional_scope(self):
        for j in range(4):
            for sign in (-1, 1):
                m, l = fixture(j, sign)
                cert = derive(m, l)
                out = verify(m, l, cert)
                self.assertEqual((out["status"], out["rank"]), ("partial", 1))
                self.assertEqual(out["fixed"], [dict(column=j, value={"rat": [1, 3]})])
                choice = select(m, [])
                self.assertEqual(choice["edit"]["column"], j)
                self.assertEqual(choice["edit"]["cut"], 0)
                self.assertEqual(choice["reason"]["score"], {"rat": [1, 3]})
                # x_j=1 is integer feasible. It need not attain the real relaxation bound.
                self.assertEqual(m["rows"][0][0][j], 3)
                with self.assertRaisesRegex(Diagnostic, "/scope"):
                    verify(*fixture(j, -sign), cert)
                with self.assertRaisesRegex(Diagnostic, "/scope"):
                    verify(*fixture((j+1)%4, sign), cert)

    def test_corrupt_origins_weights_and_omitted_basis(self):
        model = feedback(view())
        leaf, = model["leaves"]
        cert = derive(model, leaf)
        with patch("core.synthesis.face.derive", side_effect=AssertionError):
            self.assertEqual(verify(model, leaf, cert)["rank"], 2)
        for key, value in (("weights", [1, 0]), ("path", "R"), ("intervals", [[1, 4], [0, 1]])):
            with self.assertRaisesRegex(Diagnostic, "/scope"):
                verify(model, dict(leaf, **{key:value}), cert)
        for change in ("origin", "constant", "weight", "combination", "column", "coverage", "span"):
            bad = deepcopy(cert)
            if change == "origin":
                bad["atoms"][0]["source"] = ["row", 1]
            if change == "constant":
                bad["atoms"][0]["form"][0] += 1
            if change == "weight":
                bad["atoms"][0]["price"] += 1
            if change == "combination":
                bad["basis"][0]["terms"][0][1] += 1
            if change == "column":
                bad["basis"][0]["column"] = True
            if change == "coverage":
                bad["atoms"].pop()
            if change == "span":
                bad["basis"].pop()
            with self.subTest(change=change), self.assertRaises(Diagnostic):
                verify(model, leaf, bad)

    def test_zero_slacks_and_unfixed_coordinates(self):
        m, l = fixture()
        m.update(rows=[], objective=[0]*4)
        l["weights"] = []
        p = derive(m, l)
        self.assertEqual(verify(m, l, p)["rank"], 0)
        l["intervals"][2] = [1, 1]
        q = derive(m, l)
        self.assertEqual(verify(m, l, q)["fixed"], [dict(column=2, value=dict(rat=[1, 1]))])
        self.assertEqual([a["source"] for a in q["atoms"]], [["lo", 2], ["hi", 2]])
        q["atoms"][1]["source"] = ["hi", 1]
        with self.assertRaises(Diagnostic):
            verify(m, l, q)
        m, l = fixture()
        m["rows"][0][0][2] = 3
        m["objective"][2] = 3
        self.assertEqual(verify(m, l, derive(m, l))["fixed"], [])

    def test_out_of_box_and_unpriced_inequality(self):
        m, l = fixture(rhs=10)
        self.assertEqual(verify(m, l, derive(m, l))["status"], "outside")
        m, l = fixture()
        m["rows"].append(([0, 1, 0, 0], "ge", 1))
        l["weights"].append(0)
        self.assertEqual(verify(m, l, derive(m, l))["status"], "outside")
        self.assertNotEqual(select(m, [])["reason"]["rule"], "forced_distance")

    def test_redundancy_negative_fractions_and_box_endpoints(self):
        m, l = fixture(j=2, rhs=-1)
        m["objective"] = [4, -2, 6, 0]
        m["rows"] *= 2
        l.update(intervals=[[-2, 2]]*4, weights=[1, 1])
        proof = derive(m, l)
        self.assertEqual(verify(m, l, proof)["rank"], 3)
        self.assertEqual([a["source"] for a in proof["atoms"]][-2:], [["lo", 0], ["hi", 1]])
        self.assertEqual(select(m, [])["edit"]["cut"], -1)
        proof["atoms"][3]["price"] -= 1
        with self.assertRaisesRegex(Diagnostic, "/atoms/cost"):
            verify(m, l, proof)


class Audits(TestCase):
    def test_contradiction_never_yields_a_coordinate(self):
        m, l = fixture()
        m["rows"].append(([0, 3, 0, 0], "ge", 2))
        m["objective"][1] = 6
        l["weights"] = [1, 1]
        proof = derive(m, l)
        checked = verify(m, l, proof)
        self.assertEqual((checked["status"], checked["fixed"]), ("inconsistent", []))
        self.assertIn("noContact", face.certify(m, l, proof)["axioms"])
        self.assertNotEqual(select(m, [])["reason"]["rule"], "forced_distance")
        proof["conflict"][0][1] *= -1
        with self.assertRaises(Diagnostic):
            verify(m, l, proof)

    def test_kernel_refuses_forged_conditional_even_without_host_guard(self):
        model = feedback(view())
        leaf, = model["leaves"]
        cert = derive(model, leaf)
        self.assertIn("forced1", face.certify(model, leaf, cert)["axioms"])
        code, names = face.generate(cert, verify(model, leaf, cert))
        bad = code.replace("x[1]?.getD 0 =", "x[0]?.getD 0 =")
        self.assertNotEqual(code, bad)
        self.assertNotEqual(kernel.check_module(kernel.ROOT, bad, names)[0], "accepted")

    @skipUnless(find_spec("z3"), "Z3 for the candidate stage")
    def test_frozen_extension_restore_and_replay(self):
        parent = trial()
        spec = face_trial.register(parent, RAW)
        with self.assertRaises(Diagnostic):
            face_trial.register(dict(parent, arms=["forced"]), RAW)
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"face.db"
            first = face_trial.run(spec, RAW, None, path, steps=1)
            self.assertEqual(first["trace"]["stop"], "paused")
            done = face_trial.run(spec, RAW, None, path, previous=first)
            self.assertEqual(done["trace"]["history"][:1], first["trace"]["history"])
            self.assertEqual(done["trace"]["final"]["bound"]["value"], 13)
            self.assertTrue(done["trace"]["checked"])
            self.assertEqual(done["observations"]["calls"], 2)
            self.assertTrue(done["observations"]["conditional_checks"][0]["restored"])
            with patch(SOLVER, side_effect=AssertionError):
                self.assertEqual(face_trial.replay(spec, RAW, None, done)["solver_calls"], 0)
                bad = deepcopy(done)
                bad["trace"]["history"][0]["choice"]["reason"]["binding"] = "other"
                with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                    face_trial.replay(spec, RAW, None, bad)

    @skipUnless(os.environ.get("ORPROOF_P0033") and find_spec("z3"), "local registered p0033 and Z3")
    def test_rank_deficient_registered_input(self):
        raw = registered(read_file(Path(os.environ["ORPROOF_P0033"])))[0]
        parent = branch_trial.register(raw, load(PILOT.with_name("p0033-map.json")), load(EX/"p0033-trial.json"))
        with TemporaryDirectory() as tmp:
            result = face_trial.run(face_trial.register(parent, raw), raw, None, Path(tmp)/"min.db")
        trace = result["trace"]
        first = trace["history"][0]["choice"]
        why = first["reason"]
        self.assertEqual(why["analysis"]["rank"], 20)
        self.assertEqual(len(why["analysis"]["fixed"]), 13)
        self.assertEqual(first["edit"]["column"], 22)
        self.assertIn("forced23", why["kernel"]["axioms"])
        self.assertEqual(why["kernel"]["feasibility"], "not_claimed")
        self.assertEqual([t["value"]["rat"] for t in why["analysis"]["fixed"]
                          if t["value"]["rat"][1] != 1], [[74, 115], [45, 46]])
        self.assertTrue(trace["checked"])
        self.assertFalse(trace["final"]["met"])
        self.assertGreaterEqual(trace["final"]["bound"]["value"], 2551)
