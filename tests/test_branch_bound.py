"""Integer branch goals, independent kernel failures and prefix replay."""
from copy import deepcopy
from pathlib import Path
import os
from unittest import TestCase, skipUnless
from unittest.mock import patch

from core.math import Diagnostic, load
from core.synthesis.branch_bound import SCHEMA, explore, threshold
from core.transforms.symbolic import check, endpoints
from core.semantics import reify
from formal import kernel
from formal.branch_bound import certify, generate
from frontends.mps import PILOT, registered


RAW = b"""NAME fork
OBJSENSE
 MAX
ROWS
 N value
 L first
 L second
COLUMNS
 x first -2 second 2
 m0 'MARKER' 'INTORG'
 u first 1 second 1
 u value 6
 m1 'MARKER' 'INTEND'
RHS
 b first 1 second 3
 b value -7
BOUNDS
 BV bound x
 UP bound u 4
ENDATA
"""
BASE = dict(point=[3, 0], value=3, weights=[dict(rat=[1, 2])]*2)
ACTION = dict(path="", variable="y1", cut=0, method="dual")
REQUEST = dict(schema=SCHEMA, goal=dict(kind="upper", value=14),
               budget=dict(splits=2, dual_ms=5000), actions=[ACTION])
SOLVER = "core.synthesis.branch_bound.dual"


def plan(*actions, splits=2, ms=5000):
    return dict(REQUEST, actions=list(actions), budget=dict(splits=splits, dual_ms=ms))


def symbolic(request, **kwargs):
    a, b, p, _, _ = endpoints(RAW)
    return explore(a, b, p, check(a, b, p, BASE), BASE, request, "scope", **kwargs)


class GoalTests(TestCase):
    def test_direction_and_integer_threshold(self):
        a, _, p, _, _ = endpoints(RAW)
        self.assertEqual((p["scale"], p["offset"]), (6, -31))
        for direction, kind, sign in (("maximize", "upper", -1), ("minimize", "lower", 1)):
            for v in range(-50, 51):
                need = threshold(dict(reify(a), direction=direction), p, dict(kind=kind, value=v))
                self.assertLess(6*(need-1)-31, sign*v)
                self.assertLessEqual(sign*v, 6*need-31)
        for goal in [dict(kind="lower", value=14), dict(kind="upper", value=True),
                     dict(kind="upper", value=12)]:
            with self.assertRaises(Diagnostic):
                symbolic(dict(REQUEST, goal=goal))

    def test_action_frontier_and_budget(self):
        initial = symbolic(plan())
        self.assertEqual(initial["stop"], "awaiting_action")
        self.assertEqual(initial["frontier"][0]["cuts"], [
            dict(variable="y0", first=0, last=3), dict(variable="y1", first=0, last=0)])
        self.assertEqual(initial["required_target"], dict(kind="lower", value=3))
        with patch(SOLVER, side_effect=AssertionError):
            self.assertEqual(symbolic(plan(splits=0))["stop"], "budget_exhausted")
            for bad in [plan(ACTION, splits=0), plan(dict(ACTION, path="R")),
                        plan(dict(ACTION, cut=1)), plan(dict(ACTION, variable="x")),
                        plan(dict(ACTION, cut=True)), plan(dict(ACTION, method="force"))]:
                with self.assertRaises(Diagnostic):
                    symbolic(bad)
            r = symbolic(plan(dict(ACTION, method="reuse"), splits=1))
            self.assertEqual(r["effort"]["reuse"], 2)
            self.assertEqual(r["improvement"], 0)
        timeout = symbolic(plan(ACTION, splits=1, ms=0))
        self.assertEqual(timeout["effort"]["fallback"], 2)
        self.assertFalse(timeout["met"])
        self.assertEqual(timeout["stop"], "budget_exhausted")

    def test_local_strength_and_weaker_sibling(self):
        with patch(SOLVER, side_effect=[[0, 1], [0, 0]]):
            tree = symbolic(REQUEST)
        self.assertEqual(tree["steps"][0]["updates"][0],
                         dict(path="", previous=2, left=3, right=0, normalized=2))
        self.assertEqual([f["path"] for f in tree["frontier"]], ["R"])
        self.assertEqual(tree["frontier"][0]["current"]["value"], 2)
        self.assertEqual(tree["original_bound"]["value"], 19)
        with patch(SOLVER, side_effect=[[0, 1], [0, 0]]), self.assertRaisesRegex(Diagnostic, "/path"):
            symbolic(plan(ACTION, dict(ACTION, path="L", variable="y0")))

    def test_missing_wrong_and_gapped_children(self):
        with patch(SOLVER, side_effect=[[0, 1], [1, 0]]):
            saved = symbolic(REQUEST)["steps"]
        for how in ("missing", "swap", "weight", "hole", "aggregate", "duplicate"):
            steps = deepcopy(saved)
            pair = steps[0]["children"]
            if how == "missing":
                pair.pop()
            elif how == "swap":
                pair.reverse()
            elif how == "weight":
                pair[1]["weights"] = pair[0]["weights"]
            elif how == "hole":
                pair[1]["interval"][0] += 1
            elif how == "aggregate":
                steps[0]["updates"][0]["normalized"] += 1
            else:
                pair[1] = pair[0]
            with self.subTest(how=how), patch(SOLVER, side_effect=AssertionError), self.assertRaises(Diagnostic):
                symbolic(REQUEST, prefix=steps, replay=True)


class ProofTests(TestCase):
    @classmethod
    def setUpClass(cls):
        with patch(SOLVER, side_effect=[[0, 1], [1, 0]]):
            cls.saved = certify(RAW, BASE, REQUEST)

    def test_closure_and_archive(self):
        report = self.saved
        self.assertEqual(report["tree"]["original_bound"], dict(kind="upper", value=13))
        self.assertEqual(report["tree"]["gap"], 0)
        self.assertEqual(report["tree"]["stop"], "met")
        self.assertIn("treeOptimum", report["axioms"])
        self.assertIn("requestedGoal", report["axioms"])
        with patch(SOLVER, side_effect=AssertionError):
            self.assertEqual(certify(RAW, BASE, REQUEST, replay=report), report)
            with self.assertRaisesRegex(Diagnostic, "/archive"):
                certify(RAW+b"\n", BASE, REQUEST, replay=report)
            with self.assertRaisesRegex(Diagnostic, "/replay"):
                certify(RAW, BASE, REQUEST, replay=dict(report, axioms={}))

    def test_resume_without_refunding(self):
        first = dict(ACTION, method="reuse", variable="y0", cut=2)
        second = dict(ACTION, path="R")
        prefix = certify(RAW, BASE, plan(first))
        self.assertEqual(prefix["tree"]["remaining_splits"], 1)
        with patch(SOLVER, side_effect=[[0, 1], [1, 0]]) as calls:
            extended = certify(RAW, BASE, plan(first, second), resume=prefix)
            self.assertEqual(calls.call_count, 2)
        self.assertEqual(extended["tree"]["remaining_splits"], 0)
        self.assertEqual(extended["tree"]["stop"], "budget_exhausted")
        self.assertEqual(extended["tree"]["steps"][:1], prefix["tree"]["steps"])
        with patch(SOLVER, side_effect=AssertionError):
            for req in (plan(first, second, splits=3), plan(ACTION, second), plan(first)):
                with self.assertRaises(Diagnostic):
                    certify(RAW, BASE, req, resume=prefix)
            with self.assertRaisesRegex(Diagnostic, "/replay"):
                certify(RAW, BASE, plan(first, second), resume=dict(prefix, module="changed"))

    def test_bypass_host_rejected_by_lean(self):
        a, b, p, _, recipe = endpoints(RAW)
        root = check(a, b, p, BASE)
        code, names = generate(RAW, a, b, recipe, BASE, root, REQUEST, self.saved["tree"])
        for old, new in [
            ("child dest 1 (0) false", "child dest 1 (1) false"),
            ("subLBound subRBound", "subLBound subLBound"),
            ("threshold plan (oriented original.direction (14)) (3)",
             "threshold plan (oriented original.direction (14)) (2)"),
            ("(2) (3) (3) (3) legal0", "(2) (3) (3) (4) legal0")
        ]:
            with self.subTest(change=new):
                self.assertIn(old, code)
                status, _, log = kernel.check_module(kernel.ROOT, code.replace(old, new), names)
                self.assertNotEqual(status, "accepted")
                self.assertTrue("decide" in log or "type mismatch" in log, log[-500:])

    @skipUnless(os.environ.get("ORPROOF_P0033"), "pinned external MIPLIB file not supplied")
    def test_registered_tree_without_solver(self):
        raw, _ = registered(Path(os.environ["ORPROOF_P0033"]).read_bytes())
        proposal = load(PILOT.with_name("p0033-map.json"))
        request = load(PILOT.with_name("p0033-branch.json"))
        archive = load(PILOT.with_name("p0033-tree.json"))
        with patch(SOLVER, side_effect=AssertionError):
            report = certify(raw, proposal, request, replay=archive)
        tree = report["tree"]
        self.assertEqual(tree["required_target"], dict(kind="upper", value=4676))
        self.assertEqual(tree["original_bound"], dict(kind="lower", value=2551))
        self.assertEqual(tree["gap"], 538)
        self.assertEqual([s["improvement"] for s in tree["steps"]], [30, 0])
        self.assertEqual([x["path"] for x in tree["frontier"]], ["LL", "LR", "R"])
        self.assertNotIn("requestedGoal", report["axioms"])
        self.assertNotIn("treeOptimum", report["axioms"])
        self.assertIn("remainingThreshold", report["axioms"])
