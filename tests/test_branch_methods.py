"""Research methods are proposals. Only fresh verified premises authorize reuse."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic, load
from core.method_runs import Dependencies, directory
from core.synthesis.branch_methods import LIB, METHOD, RULE, SPLIT, catalog, propose, theorem_binding
from core.synthesis.branch_search import feedback
from frontends import branch_trial, face_trial
from frontends.branch_methods import ResearchHost, outcomes, study
from tests.test_branch_bound import RAW, SOLVER
from tests.test_branch_trial import trial, view
from tests.test_face import fixture


class Routing(TestCase):
    def test_two_directions_and_distinct_local_goals(self):
        index = catalog()
        self.assertIn("combine_rows@1", index.entries)
        self.assertEqual({e.kind for e in index.entries.values()}, {"method", "lemma", "algorithm"})
        scopes = []
        for j, sign, rhs, cut in [(0, 1, 1, 0), (2, -1, 5, 1)]:
            model, leaf = fixture(j, sign, rhs)
            choice, run = propose(index, model, [])
            self.assertEqual(choice["edit"]["column"], j)
            p = run["proposal"]
            self.assertEqual(p["status"], "proposal_only")
            self.assertTrue(p["method"]["forward"])
            self.assertEqual(p["method"]["goal"][2], model["direction"])
            self.assertEqual(p["lemma"]["outstanding"][0][0], "conditional_coordinate")
            self.assertEqual(p["algorithm"]["status"], "requires_replay")
            self.assertEqual([r["interval"] for r in p["subgoals"]], [[0, cut], [cut+1, 2]])
            self.assertEqual(theorem_binding(index, p), index.entries[RULE].revision)
            scopes.append(p["method"]["goal"][1])
        self.assertNotEqual(*scopes)

    def test_missing_inputs_and_no_permission(self):
        for missing in ("row_prices", "split_allowed", "search_budget", "integer_box"):
            m, leaf = fixture()
            if missing == "row_prices":
                del leaf["weights"]
            elif missing == "split_allowed":
                leaf["cuts"] = []
            elif missing == "search_budget":
                m["attempts"] = 1
            else:
                leaf["intervals"][0] = [3, 1]
            with patch("core.synthesis.branch_methods.select", side_effect=AssertionError):
                choice, run = propose(catalog(), m, [])
            self.assertEqual(run["queries"][0]["outstanding"][0][0], missing)
            self.assertIsNone(run["proposal"])
            self.assertTrue(choice is None or choice["op"] == "check")

    def test_withdrawn_rule_blocks_generator_not_other_algorithms(self):
        for entry in (RULE, SPLIT, METHOD):
            with patch("core.synthesis.branch_methods.select", side_effect=AssertionError):
                fallback, run = propose(catalog([entry]), feedback(view()), [])
            self.assertIn(entry, run["queries"][0]["blockers"])
            self.assertNotIn("equality", fallback["reason"])
            self.assertEqual(run["route"], "method_unavailable")
        _, active = propose(catalog(), feedback(view()), [])
        with self.assertRaisesRegex(Diagnostic, "E_BINDING"):
            theorem_binding(catalog([RULE]), active["proposal"])

    def test_no_self_certification_or_signature_collision(self):
        spec = load(LIB/"branch_methods.json")
        spec["entries"][-1]["theorem_ref"] = "I_proved_it"
        with self.assertRaisesRegex(Diagnostic, "E_METHOD"):
            directory(spec)
        base = load(LIB/"methods.json")
        base["predicates"]["integer_box"] = ["Nat"]
        with self.assertRaisesRegex(Diagnostic, "E_SORT"):
            directory(base, load(LIB/"branch_methods.json"))
        forged = load(LIB/"branch_methods.json")
        forged["entries"][0]["theorem_ref"] = "unrelated"
        index = directory(forged)
        _, run = propose(index, feedback(view()), [])
        with self.assertRaisesRegex(Diagnostic, "E_BINDING"):
            theorem_binding(index, run["proposal"])

    def test_no_fraction_and_unverified_attempts_stay_visible(self):
        m, _ = fixture(rhs=3)
        _, run = propose(catalog(), m, [])
        self.assertEqual(run["route"], "no_usable_fraction")
        trace = dict(arm="forced", checked=False, stop="check_incomplete",
                     final=dict(met=True, bound=dict(value=1), shortfall=0),
                     history=[dict(choice=dict(reason=dict(rule="repair")), evidence=e, improvement=0)
                              for e in (None, {"weights": None}, {})])
        work = dict(attempts=[None, dict(status="timeout"), dict(status="ok")], calls=1, lean_ns=2)
        a = outcomes(trace, work)
        self.assertEqual((a["counted"], a["missing"], a["met"]), (3, 1, False))
        self.assertFalse(a["attempts"][0]["finished"])
        self.assertEqual(a["attempts"][1]["observation"]["status"], "timeout")
        self.assertEqual(a["attempts"][1]["fallback"], ["weights"])
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            outcomes(trace, dict(work, attempts=work["attempts"][1:]))

    def test_exact_impact_without_destroying_alternatives(self):
        g = Dependencies(catalog())
        for branch in ("L", "R"):
            g.source("row/"+branch, "row", {"rhs": 3})
            g.add("proof/"+branch, "proof", "verified", [RULE, "row/"+branch])
            g.add(branch, "instance", branch, [METHOD, "proof/"+branch])
        g.add("alternative", "instance", "independent", ["combine_rows@1"])
        old = g.snapshot()
        def change(refs=(), **values):
            return g.impact(dict(withdrawn=list(refs), replace=values))
        self.assertEqual(change(**{"row/L": {"rhs": 3}})["invalidated"], [])
        changed = change(**{"row/L": {"rhs": 4}})
        self.assertEqual(changed["invalidated"], ["L"])
        self.assertEqual(changed["retained"], ["R", "alternative"])
        self.assertEqual(change([RULE])["invalidated"], ["L", "R"])
        self.assertNotIn("proof/L", change([METHOD])["causes"])
        self.assertEqual(change([RULE], **{"row/L": None})["causes"]["L"], [RULE, "row/L"])
        self.assertEqual(old, g.snapshot())
        for bad in (lambda: change(["unknown"]), lambda: change(**{"proof/L": None}),
                    lambda: g.source("row/L", "row", {"rhs": 5}),
                    lambda: g.add("cycle", "proof", "x", ["cycle"])):
            with self.assertRaises(Diagnostic):
                bad()


class Replay(TestCase):
    def test_live_gate_and_archived_study(self):
        parent = trial()
        spec = face_trial.register(parent, RAW)
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            live = ResearchHost(spec, RAW, None, root/"live")
            self.assertTrue(live.advance())
            original = live.trace()
            self.assertEqual(live.decisions[0]["instance"]["verified"], "integer_contact_excluded")
            report = dict(schema=face_trial.REPORT, pin=face_trial.identity(face_trial.PLAN, spec),
                          trace=original, observations=live.measurements())
            refs = branch_trial.run(parent, RAW, None, root/"refs", steps=1)
            with patch(SOLVER, side_effect=AssertionError):
                checked, delta = study(spec, RAW, None, report, refs, changes=dict(withdrawn=[RULE], replace={}))
            self.assertEqual(checked["solver_calls"], 0)
            run = checked["decisions"][0]
            self.assertEqual(delta["invalidated"], [run["instance"]["ref"]])
            self.assertEqual(run["instance"]["link"], checked["links"][0]["id"])
            self.assertEqual(run["instance"]["revision"], original["initial"]["head"])
            self.assertEqual(checked["against"]["ordered"], {"status": "incomplete"})
            self.assertEqual([g["path"] for g in run["proposal"]["subgoals"]], ["L", "R"])
            self.assertEqual([a["counted"] for a in checked["arms"]], [1, 1, 1])
            rows = [r for r, d in checked["dependencies"].items() if d["kind"] == "row"]
            self.assertEqual(live.graph.impact(dict(withdrawn=[], replace={rows[0]: None}))["invalidated"],
                             delta["invalidated"])
            forged = deepcopy(checked)
            forged["decisions"][0]["instance"]["link"] = "invented"
            with patch(SOLVER, side_effect=AssertionError), self.assertRaisesRegex(Diagnostic, "/method/replay"):
                study(spec, RAW, None, report, refs, previous=forged)
