"""M3. No supplied route, fractional point, dual prices or benchmark label."""
from argparse import Namespace
from copy import deepcopy
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic, load, scalar
from core.synthesis.research import replay
from frontends.research import EXAMPLES, inspect
from library.cover_discovery import CATALOG, discover, double_cover

DATA = load(EXAMPLES/"triangle.json")
GOAL = load(EXAMPLES/"goal.json")


def matches(report):
    return {r["entry"]: r for r in report["discovery"]["matches"]}


class Discovery(TestCase):
    def test_flow_against_all_half_integral_points(self):
        # Independent primal enumeration. Equality with *feasible dual prices*
        # proves the generator reaches the LP optimum, even on odd cycles.
        for n in range(1, 5):
            pairs = list(combinations(range(n), 2))
            for mask in range(1 << len(pairs)):
                edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
                grid = [x for x in product(range(3), repeat=n)
                        if all(x[u]+x[v] >= 2 for u, v in edges)]
                for w in product((0, 1, 3), repeat=n):
                    weights = [Fraction(c, 2) for c in w]
                    witness, _ = double_cover(weights, edges)
                    x = [scalar("Rat", v, "/x") for v in witness["primal"]]
                    z = [scalar("Rat", v, "/z") for v in witness["dual"]]
                    self.assertIn(tuple(v*2 for v in x), grid)
                    self.assertEqual(z[len(edges):], [0]*n)
                    self.assertTrue(all(v >= 0 for v in z))
                    for i in range(n):
                        self.assertLessEqual(sum(v for v, e in zip(z, edges) if i in e), weights[i])
                    self.assertEqual(sum(z), min(sum(c*v for c, v in zip(w, y)) for y in grid)/4)
                    self.assertEqual(sum(z), sum(c*v for c, v in zip(weights, x)))

    def test_permission_and_revocation_before_generation(self):
        without_model = dict(GOAL, allow=[e for e in GOAL["allow"] if e != "change_model"])
        with patch("library.cover_discovery.double_cover", side_effect=AssertionError):
            missing = discover(DATA, without_model, budget=1)
            removed = discover(DATA, GOAL, absent=["coordinate_charge@1"], budget=1)
        for report in (missing, removed):
            self.assertEqual(report["discovery"]["generated"], ["primal_dual@1"])
            self.assertEqual(report["status"], "unknown")
            self.assertIsNone(report["discovery"]["recommendation"])
        self.assertEqual(matches(missing)["lp_rounding@1"]["outstanding"][0][-1], "change_model")
        self.assertEqual(matches(removed)["lp_rounding@1"]["blockers"], ["coordinate_charge@1"])
        empty = discover(DATA, dict(GOAL, allow=[]))
        self.assertEqual((empty["status"], empty["spent"]), ("open", 0))
        self.assertFalse(empty["proposals"].get("round.0"))

    def test_budget_and_signature_drift(self):
        with patch("library.cover_discovery.double_cover", side_effect=AssertionError):
            empty = discover(DATA, GOAL, budget=0)
            self.assertEqual((empty["status"], empty["spent"]), ("unknown", 0))
            self.assertEqual(len(empty["discovery"]["frontier"]), 2)
            changed = load(CATALOG)
            next(e for e in changed["entries"] if e["id"] == "double_cover")["generator"] = "raise_prices"
            report = discover(DATA, GOAL, catalog=changed, budget=1)
            self.assertEqual(matches(report)["lp_rounding@1"]["decision"], "unregistered_binding")
        for limit in (1, 2, 3, 4):
            report = discover(DATA, GOAL, budget=limit)
            self.assertEqual(report["spent"], limit)
            self.assertEqual(len(report["attempts"])+len(report["discovery"]["generated"]), limit)
            self.assertNotEqual(report["status"], "proved")
        for goal in (dict(GOAL, scope="family"), dict(GOAL, allow=["change_contract"]),
                     dict(GOAL, guarantees=[GOAL["guarantees"][0], dict(GOAL["guarantees"][1], amount=1)])):
            with self.assertRaises(Diagnostic):
                discover(DATA, goal)

    def test_corrupt_generator_cannot_issue_a_proof(self):
        bad = dict(primal=[0]*3, dual=[0]*6)
        with patch("library.cover_discovery.double_cover", return_value=(bad, 0)), \
             patch("library.cover_research.verify_ratio", side_effect=AssertionError):
            report = discover(DATA, GOAL, absent=["primal_dual@1"])
        self.assertEqual(report["nodes"]["apply/round.0.optimal"]["status"], "rejected")
        self.assertIsNone(report["discovery"]["recommendation"])
        self.assertNotEqual(report["status"], "proved")

    def test_original_lean_and_withdrawal(self):
        report = discover(DATA, GOAL)
        self.assertEqual(report["spent"], 16)
        self.assertEqual(report["discovery"]["recommendation"], "apply/dual.1")
        self.assertEqual(report["goals"]["original"]["selected"], "apply/round.0")
        for row in matches(report).values():
            self.assertTrue(row["forward"])
            self.assertEqual((row["status"], row["result"]), ("proposal_only", "proved"))
            proof = report["nodes"]["apply/"+row["candidate"]]["evidence"]
            self.assertEqual(proof["contract"], report["task"]["contract"])
            self.assertIn("checkedOriginal", proof["kernel"]["axioms"])
        spec = load(CATALOG)
        spec["entries"].reverse()
        rebuilt = discover(DATA, GOAL, catalog=spec)
        replay(report, rebuilt)
        forged = deepcopy(report)
        forged["discovery"]["recommendation"] = "apply/round.0"
        with self.assertRaisesRegex(Diagnostic, "E_REPLAY"):
            replay(forged, rebuilt)
        after = discover(DATA, GOAL, withdraw=["round.0.optimal"])
        self.assertEqual(after["nodes"]["apply/round.0"]["status"], "blocked")
        self.assertEqual(after["goals"]["original"]["selected"], "apply/dual.1")
        self.assertEqual(after["result"], report["nodes"]["apply/dual.1"]["evidence"])

    def test_renamed_goal_replay_without_fixture(self):
        with TemporaryDirectory() as folder:
            path = Path(folder)/"renamed.json"
            path.write_bytes((EXAMPLES/"triangle.json").read_bytes())
            args = Namespace(problem=path, goal=EXAMPLES/"goal.json", proposals=None, budget=3,
                             withdraw=[], save=Path(folder)/"run.json", replay=None, resume=None, full=True)
            with patch("frontends.research.EXAMPLES", Path(folder)/"no_routes_here"):
                first = inspect(args)
                args.replay, args.save = args.save, None
                args.problem = EXAMPLES/"triangle.json"
                self.assertEqual(first, inspect(args))
                args.budget += 1
                with self.assertRaisesRegex(Diagnostic, "E_REPLAY"):
                    inspect(args)
                args.replay, args.resume = None, args.replay
                with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                    inspect(args)

    def test_recommendation_can_change_without_changing_the_guarantee(self):
        cycle = dict(weights=[1, 2, 1, 2, 1], edges=[[0, 1], [1, 2], [2, 3], [3, 4], [4, 0]])
        report = discover(cycle, GOAL)
        self.assertEqual(report["discovery"]["recommendation"], "apply/round.0")
        self.assertEqual([m["cost"] for m in report["discovery"]["matches"]],
                         [{"rat": [3, 1]}, {"rat": [5, 1]}])
        self.assertEqual(report["task"]["specification"]["guarantees"], GOAL["guarantees"])
