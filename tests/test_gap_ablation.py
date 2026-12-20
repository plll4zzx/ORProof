"""Regression, negative controls and actual per-route Lean certificates."""
from copy import deepcopy
from unittest import TestCase
from unittest.mock import patch

from core.backends.portfolio import Budget
from core.knowledge import Catalog
from core.math import Diagnostic, identity, load
from core.synthesis import gap
from core.synthesis.ablation import CONTROLS, MODES, generate, propose
from frontends import gap_ablation as bench

CAP = load(bench.ROOT/"examples/gap/capacity.json")
COVER = load(bench.ROOT/"examples/gap/cover.json")
LIB = load(bench.CATALOG)


class Controls(TestCase):
    def test_modes_only_change_authorized_slots(self):
        for spec in (CAP, COVER):
            parent = gap.Study(spec).parent
            for mode in MODES:
                for control in CONTROLS:
                    plan, trace = generate(spec, mode, control, LIB, 64)
                    self.assertEqual(trace["parent"], parent)
                    self.assertEqual(trace["graph"]["budget"], 64)
                    self.assertEqual(trace["baseline"]["sufficient"], False)
                    self.assertEqual(trace["routes"][0]["action"], None)
                    for a in plan["actions"]:
                        if control == "no_strengthening":
                            self.assertNotIn("add", a)
                        if mode == "original":
                            self.assertEqual(a["kind"], "provide_proof")
                        elif mode == "parameter" and a["kind"] != "provide_proof":
                            self.assertEqual(a["body"][0][:2], ["let", "picked"])
                            self.assertEqual(a["body"][0][2][0], "min")
                    self.assertEqual(len(plan["lookups"]), int(mode == "structure" and control != "no_lookup"))
        limited = dict(CAP, allow=["provide_proof"])
        plan = propose(limited, "structure", "full", LIB)
        self.assertTrue(all(a["kind"] == "provide_proof" for a in plan["actions"]))
        self.assertEqual(plan["lookups"][0]["matches"][0]["status"], "missing_premises")

    def test_no_lookup_skips_catalog_and_scan(self):
        with patch.object(Catalog, "search", side_effect=AssertionError), patch.object(
                gap, "_scan", side_effect=AssertionError):
            plan, trace = generate(COVER, "structure", "no_lookup", LIB, 64)
        self.assertIn("successor", [row["method"] for row in plan["choices"]])
        self.assertEqual(trace["graph"]["status"], "proved")
        with patch.object(Catalog, "search", autospec=True, return_value=[]) as lookup:
            empty = propose(COVER, "structure", "full", LIB)
            lookup.assert_called_once()
            self.assertEqual(empty["actions"], plan["actions"])
        with patch.object(gap, "_scan", wraps=gap._scan) as scan:
            normal, _ = generate(COVER, "structure", "full", LIB, 64)
            self.assertEqual(scan.call_count, 2)
            self.assertEqual(normal["lookups"][0]["matches"][0]["status"], "proposal_only")

    def test_fresh_bounds_charge_the_same_budget(self):
        compare = []
        for control, count in (("full", 3), ("no_reuse", 11)):
            with patch.object(gap.Study, "bound", autospec=True, side_effect=gap.Study.bound) as compute:
                plan, trace = generate(CAP, "structure", control, LIB, 64)
                self.assertEqual(compute.call_count, count)
            self.assertEqual(trace["work"]["box_points"], 25*count)
            compare.append((plan, [(r["saved_cost"], r["raised_lower"], r["status"]) for r in trace["routes"]]))
            _, limited = generate(CAP, "structure", control, LIB, 10)
            self.assertEqual(limited["graph"]["spent"], 10)
            self.assertTrue(limited["graph"]["frontier"])
        self.assertEqual(*compare)

    def test_pairing_excludes_unproved_and_tracks_loss(self):
        a = dict(cost=12, steps=5)
        b = dict(cost=14, steps=6)
        self.assertIsNone(bench.paired({"x": a}, {"x": None})["deltas"])
        report = bench.paired(dict(x=a, y=None, z=a), dict(x=b, y=a, z=None))
        self.assertEqual(report["deltas"], [dict(task="x", cost_delta=2, steps_delta=1)])
        self.assertEqual((report["regressions"], report["gained"], report["lost"]), (["x"], ["y"], ["z"]))

    def test_timeout_denominator_and_replay(self):
        fresh = bench.experiment([CAP, COVER], wall_ms=0)
        self.assertEqual(len(fresh["evidence"]["cells"]), 24)
        for group in fresh["evidence"]["summary"]["arms"].values():
            self.assertEqual(group["tasks"], 2)
            self.assertEqual(group["passed"], 0)
            self.assertEqual(group["failures"], dict(timeout=2))
        self.assertIs(bench.replay(deepcopy(fresh), fresh), fresh)
        altered = deepcopy(fresh)
        altered["evidence"]["cells"][0]["status"] = "proved"
        altered["receipt"] = identity("gap.ablation.v1", altered["evidence"])
        with self.assertRaises(Diagnostic):
            bench.replay(altered, fresh)
        altered = deepcopy(fresh)
        altered["observations"][0]["elapsed_ns"] += 1
        with self.assertRaises(Diagnostic):
            bench.replay(altered, fresh)
        with self.assertRaises(Diagnostic):
            bench.experiment([CAP, CAP], wall_ms=0)

    def test_interrupted_result_cannot_count(self):
        run = dict(interruption="timeout", elapsed_ns=10, state=dict(phase="generated", work={"steps": 5}))
        with patch.object(bench.isolated, "run", return_value=run):
            row, _ = bench._cell(dict(parent="task", spec=CAP), "original", "full", LIB, 64, Budget(1, 0, 0))
        self.assertEqual(row["evidence"]["work"]["steps"], 5)
        self.assertEqual(bench.summarize([row])["arms"]["original/full"]["passed"], 0)


class KernelControls(TestCase):
    def test_route_local_lean_declarations(self):
        budget = Budget(120000, 0, 4*1024**3)
        task = bench.freeze([COVER], 64, budget)["tasks"][0]
        results = []
        for control, counts in (("full", (2, 6)), ("no_reuse", (7, 7))):
            row, run = bench._cell(task, "structure", control, LIB, 64, budget)
            self.assertEqual(row["status"], "proved", run)
            result = row["evidence"]["result"]
            proof = row["evidence"]["trace"]["proof"]
            self.assertEqual((result["lower_proofs"], result["upper_proofs"]), counts)
            self.assertEqual(len({c["lower"] for c in proof["comparisons"].values()}), counts[0])
            for label in proof["leaves"].values():
                self.assertIn(label, proof["axioms"])
            self.assertIn("selectedRatio", proof["axioms"])
            self.assertEqual(run["times"]["curve"][-1]["cost"], 5)
            self.assertGreater(run["times"]["certified_ns"], run["times"]["first_feasible_ns"])
            self.assertGreater(run["peak_worker_bytes"], 0)
            self.assertEqual(result["certificates"], 4)
            self.assertEqual(result["programs"], 3)
            results.append(result["best"]["cost"])
        self.assertEqual(results, [5, 5])
