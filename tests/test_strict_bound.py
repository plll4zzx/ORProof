"""Strict integer bounds are local to a priced leaf and its pre-edit receipt."""
from copy import deepcopy
from importlib.util import find_spec
import os
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless
from unittest.mock import patch

from core.math import Diagnostic, load
from core.semantics import reify
from core.synthesis import branch_policy, face
from core.synthesis.branch_search import feedback
from core.synthesis.strict_bound import derive, propagate, rounded
from core.transforms.symbolic import endpoints
from formal import branch_bound, face_link, kernel, strict_bound
from formal import face as conditional
from frontends import branch_trial, face_trial, strict_bound as study
from frontends.mps import PILOT, read_file, registered
from tests.test_branch_bound import BASE, RAW, SOLVER, plan
from tests.test_branch_trial import EX, trial


class Arithmetic(TestCase):
    def test_strict_ceiling_and_no_second_increase(self):
        for k in range(1, 12):
            for r in range(-40, 41):
                z = -(-r // k)
                price = dict(denominator=k, residual=r, normalized=z)
                new = rounded(price)
                self.assertEqual(new, z + (r % k == 0))
                self.assertLessEqual(k * (new - 1), r)
                self.assertLess(r, k * new)
                if new != z:
                    with self.assertRaisesRegex(Diagnostic, "E_ROUND"):
                        rounded(dict(price, normalized=new))
        for k in (False, True, 0, -1, 1.0):
            with self.assertRaisesRegex(Diagnostic, "E_ROUND"):
                rounded(dict(denominator=k, residual=0, normalized=0))

    def test_rejoin_at_every_ancestor_and_keep_weaker_sibling(self):
        def node(path, z):
            return dict(path=path, certificate=dict(denominator=2, residual=2*z, normalized=z))

        def cut(path, left, right):
            return dict(action=dict(path=path), children=[node(path+"L", left), node(path+"R", right)],
                        updates=[])

        tree = dict(steps=[cut("", 2, 2), cut("L", 2, 4)], frontier=[dict(path="LL")])
        price = node("LL", 2)["certificate"]
        root = node("", 2)
        result = propagate(root, tree, "LL", price)
        self.assertEqual([u["normalized"] for u in result["joins"]], [3, 2])
        self.assertEqual(result["normalized"], 2)
        for path, cert in [("", price), ("L", price), ("R", price), ("LL", dict(price, residual=3))]:
            with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                propagate(root, tree, path, cert)

    def test_repeated_evidence_never_adds_and_paused_is_not_checked(self):
        goal = dict(kind="upper", value=13)
        trace = dict(checked=False, final=dict(bound=dict(kind="upper", value=19), gap=6))
        proof = dict(id="same", result=dict(original=goal, gap=0))
        outcome = study.best(trace, [proof, proof], goal)
        self.assertEqual(outcome["bound"], goal)
        self.assertFalse(outcome["met"] or outcome["optimal"])
        trace["checked"] = True
        self.assertTrue(study.best(trace, [proof, proof], goal)["optimal"])


class Leaf(TestCase):
    def test_strict_child_then_join_and_reverse_objective(self):
        # y0 <= 2 leaves only fractional contact at y1 = 1/2.
        # The sibling y0 >= 3 already has the required lower bound.
        action = dict(path="", variable="y0", cut=2, method="provided", left=BASE["weights"], right=[0, 0])
        request = plan(action)
        receipt = branch_bound.certify(RAW, BASE, request)
        target = reify(endpoints(RAW)[1])
        remaining = dict(attempts=3, splits=1)
        reply = dict(result=dict(target=target, request=request, proposal=BASE), remaining=remaining,
                     obligations=branch_policy.explain(receipt, dict(split=["L"], weights=[]), remaining))
        model = feedback(reply)
        choice = face.select(model, [])
        reason = choice["reason"]
        leaf = next(t for t in model["leaves"] if t["path"] == "L")
        reason.update(origins=face_trial.origins(target, reason["equality"]), binding="child",
                      kernel=conditional.certify(model, leaf, reason["equality"]))
        link = face_link.certify(RAW, None, receipt, choice, reply)
        with self.assertRaisesRegex(Diagnostic, "/branch"):
            derive(RAW, None, receipt, dict(link, branch="other"))
        proof, _ = strict_bound.certify(RAW, None, receipt, choice, reply, link)
        result = proof["result"]
        self.assertEqual((result["path"], result["previous"], result["strict"]), ("L", 2, 3))
        self.assertEqual(result["joins"], [dict(path="", previous=2, left=3, right=3, normalized=3)])
        self.assertEqual(result["original"], dict(kind="upper", value=13))
        self.assertEqual((result["gain"], result["gap"]), (6, 0))
        for lemma in ("strictGainIff", "strictLeaf", "strictJoin0", "strictOriginal", "strictOptimum"):
            self.assertIn(lemma, proof["axioms"])
        # Bypass the Python arithmetic and try to spend the exclusion twice.
        code, names = strict_bound.generate(RAW, None, receipt, choice, reply, link, dict(result, strict=4))
        status, _, log = kernel.check_module(kernel.ROOT, code, names)
        self.assertNotEqual(status, "accepted")
        line = next(i for i, s in enumerate(code.splitlines(), 1) if s.startswith("theorem strictFormula "))
        self.assertIn(f"Replay.lean:{line}:", log)


class Registered(TestCase):
    def test_stop_at_root_replay_and_reject_forged_conclusion(self):
        parent = face_trial.register(trial(), RAW)
        spec = study.register(parent, RAW)
        with TemporaryDirectory() as folder, patch(SOLVER, side_effect=AssertionError):
            report = study.run(spec, RAW, None, Path(folder)/"strict.db")
            checked = study.replay(spec, RAW, None, report)
            self.assertTrue(checked["conclusion"]["optimal"])
            self.assertEqual(checked["conclusion"]["bound"], dict(kind="upper", value=13))
            self.assertEqual(checked["strict"]["stop"], "strict_met")
            self.assertEqual(checked["strict"]["splits"], 0)
            self.assertEqual(checked["strict"]["observed_calls"], 0)
            self.assertEqual(checked["strict"]["attempts"], 1)
            self.assertEqual(checked["solver_calls"], 0)
            forged = deepcopy(report)
            forged["trace"]["conclusion"]["bound"]["value"] = 12
            with self.assertRaisesRegex(Diagnostic, "/trace"):
                study.replay(spec, RAW, None, forged)

    @skipUnless(os.environ.get("ORPROOF_P0033") and find_spec("z3"), "registered p0033 and Z3")
    def test_fractional_residuals_survive_resume_and_replay(self):
        raw = registered(read_file(Path(os.environ["ORPROOF_P0033"])))[0]
        base = branch_trial.register(raw, load(PILOT.with_name("p0033-map.json")), load(EX/"p0033-trial.json"))
        spec = study.register(face_trial.register(base, raw), raw)
        with TemporaryDirectory() as folder:
            state = Path(folder)/"study.db"
            first = study.run(spec, raw, None, state, steps=1)
            self.assertEqual(first["trace"]["stop"], "paused")
            report = study.run(spec, raw, None, state, previous=first)
        with patch(SOLVER, side_effect=AssertionError):
            checked = study.replay(spec, raw, None, report)
        self.assertEqual(checked["strict"]["splits"], 2)
        self.assertFalse(checked["conclusion"]["met"])
        self.assertEqual([p["result"]["path"] for p in report["trace"]["proofs"]], ["", "L"])
        for proof in report["trace"]["proofs"]:
            price, result = proof["price"], proof["result"]
            self.assertNotEqual(price["residual"] % price["denominator"], 0)
            self.assertEqual(result["strict"], result["previous"])
            self.assertEqual(result["gain"], 0)
        self.assertEqual([m["restored"] for m in report["observations"]["strict_checks"]], [True, False])
