"""Dependency-sensitive Lean checks on a two-variable integer model."""
from copy import deepcopy
import subprocess
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic
from formal import branch_cache
from formal.branch_bound import certify
from frontends.branch_review import review
from tests.test_branch_bound import ACTION, BASE, RAW, SOLVER, plan, symbolic

SPLIT = dict(ACTION, method="provided", left=[0, 1], right=[1, 0])
WEAK = dict(SPLIT, left=[0, 0])


def request(action, value=14):
    return dict(plan(action), goal=dict(kind="upper", value=value))


class Inputs(TestCase):
    def test_cannot_confuse_candidate_and_verified_fact(self):
        with patch(SOLVER, side_effect=AssertionError):
            steps = symbolic(request(SPLIT))["steps"]
            with self.assertRaises(Diagnostic):
                symbolic(request(WEAK), prefix=steps, replay=True)
            steps[0]["children"][0]["weights"] = [0, 0]
            with self.assertRaisesRegex(Diagnostic, "/weights"):
                symbolic(request(SPLIT), prefix=steps, replay=True)
            for bad in (None, [0], [0, -1], [True, 0]):
                with self.assertRaises(Diagnostic):
                    symbolic(request(dict(SPLIT, right=bad)))

    def test_reject_stale_or_injected_cache(self):
        s = branch_cache.Session()
        msg = dict(base=0, rule="bound.v1", request=request(SPLIT))
        for bad in (dict(msg, base=1), dict(msg, base=False), dict(msg, cache={"proved": True}),
                    dict(msg, rule="unchecked")):
            with self.assertRaises(Diagnostic):
                review(s, RAW, BASE, None, bad)
        self.assertEqual(s.revision, 0)


class RevisionTests(TestCase):
    @classmethod
    def setUpClass(cls):
        session = branch_cache.Session(compare=True)
        cls.runs = []
        configs = [(SPLIT, 14, "bound.v1"), (WEAK, 14, "bound.v1"),
                   (WEAK, 15, "bound.v1"), (WEAK, 15, "ceiling.v2"),
                   (dict(WEAK, variable="y0", cut=2), 15, "ceiling.v2"),
                   (dict(WEAK, variable="y0", cut=1), 15, "ceiling.v2")]
        with patch(SOLVER, side_effect=AssertionError):
            for i, (action, goal, version) in enumerate(configs):
                msg = dict(base=i, rule=version, request=request(action, goal))
                cls.runs.append(review(session, RAW, BASE, None, msg, full=True))
            minimum = dict(plan(SPLIT), goal=dict(kind="lower", value=7))
            cls.changed = certify(RAW.replace(b" MAX", b" MIN"), BASE, minimum, session=session)
            cls.direction = session.last

    def test_single_leaf_and_ancestor_closure(self):
        first, second = self.runs[:2]
        self.assertEqual(first["result"]["gap"], 0)
        self.assertIn("treeOptimum", first["receipt"]["axioms"])
        self.assertNotIn("treeOptimum", second["receipt"]["axioms"])
        self.assertFalse(second["result"]["met"])
        self.assertEqual(second["proof"]["checked"], ["leaf/L", "merged0_0", "bounds", "guarantee", "gap"])
        self.assertIn("leaf/R", second["proof"]["reused"])
        self.assertEqual(second["proof"]["graph"]["leaf/R"], first["proof"]["graph"]["leaf/R"])
        self.assertLess(second["proof"]["checked_declarations"], first["proof"]["checked_declarations"])

    def test_only_goal_rule_and_cut(self):
        self.assertEqual(self.runs[2]["proof"]["checked"], ["threshold", "guarantee"])
        self.assertEqual(self.runs[3]["proof"]["checked"],
                         ["leaf/L", "leaf/R", "merged0_0", "bounds", "guarantee", "gap"])
        self.assertIn("subLRounded", self.runs[3]["receipt"]["axioms"])
        for run in self.runs[4:]:
            self.assertEqual(set(run["proof"]["reused"]), {"model", "root", "rules", "threshold"})
            self.assertIn("cut/", run["proof"]["checked"])

    def test_direction_and_cold(self):
        self.assertEqual(self.direction["reused"], ["rules"])
        self.assertEqual(self.changed["tree"]["original_bound"]["kind"], "lower")
        for report in [self.direction, *(r["proof"] for r in self.runs)]:
            self.assertTrue(report["cold_match"])
            self.assertEqual(report["total_declarations"], report["cold"]["declarations"])

    def test_failed_replay_and_timeout_do_not_commit(self):
        s = branch_cache.Session()
        first = certify(RAW, BASE, request(SPLIT), session=s)
        first["axioms"].clear()
        with patch.object(branch_cache, "_compile", side_effect=AssertionError):
            out = certify(RAW, BASE, request(SPLIT), session=s)
            self.assertTrue(out["axioms"])
            self.assertEqual(s.last["checked"], [])
            self.assertEqual(s.last["compiled_bytes"], 0)
        with patch.object(branch_cache, "_compile", side_effect=subprocess.TimeoutExpired("lean", 1)):
            with self.assertRaises(subprocess.TimeoutExpired):
                certify(RAW, BASE, request(WEAK), session=s)
        self.assertEqual(s.revision, 2)
        self.assertEqual(s.last["checked"], [])
        forged = deepcopy(self.runs[1]["receipt"])
        forged["tree"]["met"] = True
        with self.assertRaisesRegex(Diagnostic, "/replay"):
            certify(RAW, BASE, request(WEAK), session=s, replay=forged)
        self.assertEqual(s.revision, 2)
        certify(RAW, BASE, request(WEAK), session=s)
        self.assertIn("leaf/L", s.last["checked"])
        self.assertIn("leaf/R", s.last["reused"])
        # Deleted goals are reported separately. A new session treats JSON as evidence only.
        certify(RAW, BASE, plan(), session=s)
        self.assertIn("leaf/L", s.last["removed"])
        fresh = branch_cache.Session()
        certify(RAW, BASE, request(SPLIT), session=fresh, replay=out)
        self.assertFalse(fresh.last["reused"])
