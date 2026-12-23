"""Exercise the common controller without substituting mock proofs for Lean results."""
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.knowledge import Catalog
from core.math import identity
from core.synthesis import reformulation
from tests.p7 import research_matrix as matrix


class Matrix(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = matrix.manifest()

    def generate(self, task, mode, control, budget=64):
        return matrix.generate(task["spec"], mode, control, self.plan["catalog"], budget)

    def test_factorial_and_one_switch_at_a_time(self):
        cells = list(matrix.grid(self.plan))
        self.assertEqual(len(cells), 36)
        self.assertEqual(len({(t["parent"], m, c) for t, m, c in cells}), 36)
        for task in self.plan["tasks"]:
            for mode in self.plan["modes"]:
                plan, trace = self.generate(task, mode, "full")
                self.assertGreater(trace["work"]["reformulation"]["proposals"], 0)
                self.assertEqual(bool(plan["lookups"]), mode == "structure")
                for off in matrix.CONTROLS[1:]:
                    self.assertEqual(sum(matrix.switches(off).values()), 2)
                    other, trial = self.generate(task, mode, off)
                    self.assertEqual(trial["host"], trace["host"])
                    self.assertEqual(trial["graph"]["budget"], 64)
                    self.assertLessEqual(trial["graph"]["spent"], 64)
                    self.assertEqual("reformulation" in trial["work"], off != "no_reformulation")
                    if off == "no_lookup":
                        self.assertEqual(other["lookups"], [])
                        self.assertEqual(other["choices"], [r for r in plan["choices"] if "entry" not in r])
                    else:
                        self.assertEqual(other, plan)
                    if off == "no_reformulation":
                        self.assertEqual(trace["routes"], trial["routes"])
                    if off == "no_reuse":
                        self.assertGreater(trial["work"]["rule_attempts"], trace["work"]["rule_attempts"])
                        self.assertEqual([r["comparison"].get("upper") for r in trial["routes"]],
                                         [r["comparison"].get("upper") for r in trace["routes"]])

    def test_no_disabled_call_or_budget_top_up(self):
        task = self.plan["tasks"][0]
        with patch.object(Catalog, "search", side_effect=AssertionError):
            self.generate(task, "structure", "no_lookup")
        with patch.object(reformulation, "solve", side_effect=AssertionError):
            self.generate(task, "structure", "no_reformulation")
        for control in matrix.CONTROLS:
            _, trace = self.generate(task, "structure", control, 1)
            self.assertEqual(trace["work"]["rule_attempts"], 1)
            self.assertEqual(trace["status"], "open")
        with self.assertRaises(ValueError):
            matrix.switches("typo")

    def test_timeout_denominator_receipt_and_plan_binding(self):
        cells = [dict(task=t["parent"], mode=m, control=c, status="timeout", evidence={})
                 for t, m, c in matrix.grid(self.plan)]
        summary = matrix.summary(self.plan, cells)
        self.assertTrue(all(a["failures"] == {"timeout": 3} for a in summary["arms"].values()))
        self.assertTrue(all(pair["agreement"] is None for pair in summary["reformulation"]))
        self.assertTrue(all(c["deltas"] is None for c in summary["contrasts"].values()))
        for wrong in [cells[:-1], cells[::-1], cells[:1]+cells[:-1]]:
            with self.assertRaises(ValueError):
                matrix.summary(self.plan, wrong)
        data = dict(evidence=dict(plan=self.plan, cells=cells, summary=summary), observations=[{}]*len(cells))
        receipt = identity(matrix.SCHEMA, data)
        with TemporaryDirectory() as folder:
            path = Path(folder)/"report.json"
            matrix.save(path, data)
            self.assertEqual(matrix.read_prior(path, receipt, self.plan), data["evidence"])
            changed = deepcopy(self.plan)
            changed["limits"]["rules"] += 1
            with self.assertRaises(ValueError):
                matrix.read_prior(path, receipt, changed)
            data["observations"].pop()
            path.write_text(json.dumps(data))
            for digest in (receipt, identity(matrix.SCHEMA, data)):
                with self.assertRaises(ValueError):
                    matrix.read_prior(path, digest, self.plan)


class PublishedMatrix(TestCase):
    def test_recompute_public_pairs_from_approved_routes(self):
        from tests.p7.matrix_results import rows
        report = json.loads((matrix.ROOT/"tests/p7/receipts/m3-matrix.json").read_bytes())
        self.assertEqual(identity(matrix.SCHEMA, report), "e510d0419d0dba683197b8b530b7985181464898940b034c1795193d2f15547d")
        ev = report["evidence"]
        self.assertEqual(identity("m3.plan", ev["plan"]), "d186b2f6c3ad8caac984d4bf2606e6e60185ebaebe7eabbe683723c71e7c8827")
        table = list(rows(report))
        self.assertEqual(len(table), 36)
        self.assertEqual(len(ev["summary"]["reformulation"]), 9)
        self.assertTrue(all(p["agreement"] for p in ev["summary"]["reformulation"]))
        for cell, row, obs in zip(ev["cells"], table, report["observations"], strict=True):
            state = cell["evidence"]
            trace = state["trace"]
            self.assertIn(cell["status"], ("proved", "open"))
            self.assertEqual(bool(row["maps"]), row["control"] != "no_reformulation")
            self.assertEqual(bool(row["lookups"]), row["mode"] == "structure" and row["control"] != "no_lookup")
            self.assertLessEqual(row["first_feasible_ns"], row["wall_ns"])
            self.assertEqual(obs["times"]["curve"][0]["at_ns"], row["first_feasible_ns"])
            claims = trace["proof"]["comparisons"]
            qualified = [(r["comparison"]["upper"], r["name"]) for r in trace["routes"]
                         if claims.get(r["name"], {}).get("claim") == "ratio"]
            self.assertEqual(len(qualified), row["certificates"])
            self.assertEqual(bool(qualified), row["status"] == "proved")
            if qualified:
                self.assertEqual(min(qualified)[0], row["best_verified_cost"])
                self.assertIn("selectedRatio", trace["proof"]["axioms"])
            else:
                self.assertIsNone(row["best_verified_cost"])
                self.assertIsNone(row["certified_ns"])
        direct = [row for row in table if row["control"] == "full"]
        for mode in matrix.MODES:
            data = [row for row in direct if row["mode"] == mode]
            arm = ev["summary"]["arms"][mode+"/full"]
            self.assertEqual(sum(r["status"] == "proved" for r in data), arm["passed"])
            self.assertEqual(sum(r["certified_programs"] for r in data), arm["programs"])
        lost = ev["summary"]["contrasts"]["structure/full -> structure/no_lookup"]["lost"]
        self.assertEqual(lost, [ev["plan"]["tasks"][2]["parent"]])
        report["observations"][0]["with_children"] = 0
        with self.assertRaises(ValueError):
            list(rows(report))

    def test_second_run_binds_the_same_evidence_and_separate_measurements(self):
        from tests.p7.matrix_results import rows
        folder = matrix.ROOT/"tests/p7/receipts"
        first = json.loads((folder/"m3-matrix.json").read_bytes())
        replay = json.loads((folder/"m3-replay.json").read_bytes())
        self.assertEqual(replay["evidence_digest"], identity("m3.evidence", first["evidence"]))
        reconstructed = dict(evidence=first["evidence"], observations=replay["observations"])
        self.assertEqual(identity(matrix.SCHEMA, reconstructed), replay["receipt"])
        self.assertEqual(replay["receipt"], "eae0fe601b4b92f6693ec85456c21a9ca4f84559e338bdba6a37a53cb638362a")
        self.assertEqual(len(list(rows(reconstructed))), 36)
