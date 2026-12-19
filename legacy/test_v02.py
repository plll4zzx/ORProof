"""Acceptance tests for typed models, evidence, and the 0.2 synthesis loop."""
import json
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from orproof import Model, load, main
from orproof_core.evidence import Ledger, bundle, replay
from orproof_core.scheduling import PATTERN, Policy, jobs_of, lower_bound, optimum, place
from orproof_core.search import Line, choices, envelope, rank
from orproof_core.synthesis import synthesize


TASK = "tasks/schedule.json"
MODEL = "models/two_machines.orp"
FIVE = "models/five_jobs.json"
THREE = "models/three_jobs.json"


def bound_model(jobs):
    return Model(Path(MODEL).read_text(encoding="utf8"), {"n": len(jobs), "p": jobs})


class EvidenceTests(unittest.TestCase):
    def test_parameter_binding_and_scope(self):
        a, b = bound_model([1, 2]), bound_model([2, 1])
        self.assertEqual(a.scope.problem, b.scope.problem)
        self.assertNotEqual(a.scope.instance, b.scope.instance)
        obj = bundle(a, [{"kind": "workload"}])
        with self.assertRaisesRegex(ValueError, "E_SCOPE"):
            replay(b, obj)
        obj["scope"]["direction"] = "maximize"
        with self.assertRaisesRegex(ValueError, "E_SCOPE"):
            replay(a, obj)
        for data in (
            {"n": 1},
            {"n": 1, "p": [1, 2]},
            {"n": 1, "p": [False]},
            {"n": 1, "p": [1], "extra": 0},
        ):
            with self.assertRaisesRegex(ValueError, "E_DATA"):
                Model(PATTERN, data)

    def test_evidence_without_search(self):
        with TemporaryDirectory() as tmp, patch("orproof.solve", side_effect=AssertionError):
            path = str(Path(tmp) / "combined.json")
            result = main(
                [
                    "compose",
                    MODEL,
                    "--data",
                    FIVE,
                    "results/schedule-fast.json",
                    "workload",
                    "models/schedule.point.json",
                    "--out",
                    path,
                    "--decide",
                ]
            )
            self.assertEqual(
                [(s["root"]["lower"], s["root"]["upper"]) for s in result["trace"]],
                [(3, 7), (6, 7), (6, 6)],
            )
            self.assertEqual(main(["verify", MODEL, path, "--data", FIVE, "--decide"]), result)
            with self.assertRaisesRegex(ValueError, "E_SCOPE"):
                main(["verify", MODEL, path, "--data", THREE])
            with self.assertRaisesRegex(ValueError, "E_SCOPE"):
                main(["compose", MODEL, path, "--data", THREE])

    def test_maximize_and_local_scope(self):
        for direction, cost in (("minimize", 0), ("maximize", 3)):
            m = Model(f"var x in 0..3\n{direction} x")
            ledger = Ledger(m)
            ledger.add({"kind": "interval", "region": {"x": [1, 2]}})
            self.assertFalse(ledger.trace[-1]["fact"]["root"])
            self.assertEqual(ledger.result()["status"], "unknown")
            self.assertIsNone(ledger.lower)
            self.assertIsNone(ledger.upper)
            ledger.add({"kind": "interval", "region": {}})
            for x in (1, cost, 2):
                ledger.add({"kind": "point", "point": {"x": x}})
            self.assertEqual(
                ledger.result(),
                {"status": "optimal", "point": {"x": cost}, "lower": cost, "upper": cost},
            )
            for region in ({"x": [-1, 1]}, {"x": [2, 1]}, {"y": [0, 0]}, {"x": [False, 1]}):
                with self.assertRaisesRegex(ValueError, "E_REGION"):
                    ledger.add({"kind": "interval", "region": region})

    def test_reject_unchecked_bounds_and_incompatible_models(self):
        model = bound_model([1, 2])
        for step in (
            {"kind": "workload", "lower": 999},
            {"kind": "score", "value": 1},
            {"kind": "point", "point": {"m[0]": 0, "m[1]": 3}},
            {"kind": "interval", "region": {}, "lower": 99},
        ):
            with self.assertRaises(ValueError):
                replay(model, bundle(model, [step]))
        for invalid in (
            PATTERN.replace("minimize", "maximize"),
            PATTERN.replace("max(", "min("),
            PATTERN + "require m[0] == 1",
            PATTERN.replace("0..1", "0..2"),
        ):
            with self.assertRaisesRegex(ValueError, "E_MODEL"):
                jobs_of(Model(invalid, {"p": [1, 1], "n": 2}))
        with self.assertRaisesRegex(ValueError, "E_MODEL"):
            jobs_of(bound_model([1, -2]))

    def test_zero_and_empty(self):
        for jobs in ([], [0], [0, 0]):
            m = bound_model(jobs)
            plan = dict.fromkeys(m.box, 0)
            result = replay(m, bundle(m, [{"kind": "workload"}, {"kind": "point", "point": plan}]))
            self.assertEqual(
                (result["lower"], result["upper"], result["status"]), (0, 0, "optimal")
            )

    def test_empty_region_and_infeasibility(self):
        m = Model("var x in 0..1\nrequire x >= 2\nminimize x")
        ledger = Ledger(m)
        ledger.add({"kind": "interval", "region": {"x": [0, 0]}})
        self.assertEqual(ledger.result()["status"], "unknown")
        ledger.add({"kind": "interval", "region": {}})
        self.assertEqual(ledger.result()["status"], "infeasible")


class SearchTests(unittest.TestCase):
    def test_generic_search(self):
        lines = [Line("x", F(1), F(2)), Line("y", F(2), F(-1))]
        self.assertEqual(envelope(lines), (F(5, 3), (F(1, 3), F(1, 3))))
        self.assertEqual(envelope(lines + [Line("flat", F(2), F(0))]), (F(2), (F(0), F(1, 2))))
        self.assertIsNone(envelope(lines, F(3, 2))[1])
        winner, _ = rank(
            choices({"order": ["drop", "keep"]}),
            lambda p: {"status": "rejected"}
            if p["order"] == "drop"
            else {"status": "eligible", "score": 5},
        )
        self.assertEqual(winner["policy"]["order"], "keep")

    def test_no_silent_goal_changes(self):
        result = main(["synthesize", TASK, "--target", "5/4"])
        self.assertEqual(result["status"], "refuted")
        self.assertEqual(result["counterexample"]["jobs"], [2, 2, 2])
        self.assertEqual(min(result["counterexample"]["costs_in_binary_order"]), 4)
        other = main(["synthesize", TASK, "--target", "5/4", "--reference", "optimum"])
        self.assertEqual(other["status"], "unknown")
        self.assertNotIn("counterexample", other)
        self.assertNotEqual(other["task_id"], result["task_id"])
        obj = load(TASK)
        obj["contract"].update(scope="finite", rho="5/4")
        obj["evaluation"]["values"] = [1]
        self.assertEqual(synthesize(obj)["status"], "unknown")

    def test_invalid_tasks(self):
        for modify in (
            lambda o: o["conditions"].pop(),
            lambda o: o["conditions"][0].update(slope=0),
            lambda o: o["contract"].update(rho=1.5),
            lambda o: o["contract"].update(rho="1/0"),
            lambda o: o["contract"].update(nonworse="false"),
            lambda o: o["axes"].update(pivot=["random"]),
            lambda o: o["evaluation"].update(held_out=[4]),
            lambda o: o.update(family="knapsack"),
        ):
            task = load(TASK)
            modify(task)
            with self.assertRaises(ValueError):
                synthesize(task)

    def test_task_conditions_are_inputs(self):
        task = load(TASK)
        task["conditions"].append({"name": "floor", "slope": 0, "intercept": "3/2"})
        task["contract"].update(scope="finite", reference="optimum")
        task["evaluation"] = {"values": [0, 2], "training": [0, 1], "held_out": [2]}
        result = synthesize(task)
        self.assertEqual(result["search"]["threshold_interval"], ["1/2", "1"])
        self.assertEqual(result["selected"]["threshold"], "1")
        self.assertEqual(result["status"], "finite_verified")
        self.assertEqual(result["claims"][1]["status"], "open")

    def test_baseline_and_guarded(self):
        result = main(["synthesize", TASK, "--target", "3/2"])
        self.assertEqual(result["search"]["threshold_interval"], ["1/2", "1"])
        self.assertEqual(result["held_out"]["equal"], 5120)
        result = main(["synthesize", TASK, "--nonworse"])
        h = result["held_out"]
        self.assertEqual((h["better"], h["equal"], h["worse"], h["extra_runs"]), (11, 5109, 0, 11))

    def test_cli_round_trip(self):
        with TemporaryDirectory() as tmp:
            policy, rows, proof = [
                str(Path(tmp) / n) for n in ("p.json", "rows.jsonl", "proof.json")
            ]
            result = main(["synthesize", TASK, "--policy-out", policy, "--rows", rows])
            self.assertEqual(result["status"], "candidate")
            self.assertEqual(result["claims"][0]["status"], "open")
            self.assertEqual(result["selected"], load(policy))
            self.assertEqual(result["search"]["threshold_interval"], ["2/3", "2/3"])
            self.assertEqual(result["training_cases"], 340)
            self.assertEqual(result["selected"]["pivot"], "largest")
            h = result["held_out"]
            self.assertEqual((h["better"], h["equal"], h["worse"]), (42, 5068, 10))
            lines = [json.loads(row) for row in Path(rows).read_text().splitlines()]
            self.assertEqual(len(lines), 4 * 340 + 5120)
            self.assertEqual(
                sum(x["cost"] for x in lines if x["split"] == "held_out"), h["cost_sum"]
            )
            self.assertEqual(main(["check", MODEL, policy, "--data", FIVE])["family_proof"], "open")
            solved = main(["run", MODEL, policy, proof, "--data", FIVE])
            v = main(["verify", MODEL, proof, "--data", FIVE])
            self.assertEqual(v["upper"], solved["upper"])
            self.assertEqual(v["lower"], 6)
            with self.assertRaisesRegex(ValueError, "E_GOAL"):
                main(["run", MODEL, policy, "--data", FIVE, "--decide"])
            with self.assertRaisesRegex(ValueError, "E_OUTPUT"):
                main(["synthesize", TASK, "--policy-out", policy])

    def test_stuck_and_bad_permutation(self):
        with self.assertRaisesRegex(ValueError, "E_ENABLED"):
            place([1, 1, 2], [0, 1, 2], F(1), "light")
        for order in ([0, 1], [0, 0, 1], [0, 1, 3], [False, 1, 2]):
            with self.assertRaisesRegex(ValueError, "E_PERMUTATION"):
                place([1, 1, 2], order, F(4, 3), "light")

    def test_exhaustive_policy_quality(self):
        for n in range(5):
            for jobs in product(range(4), repeat=n):
                exact = min(
                    max(z, sum(jobs) - z)
                    for z in (
                        sum(a * b for a, b in zip(jobs, bits)) for bits in product((0, 1), repeat=n)
                    )
                )
                self.assertEqual(optimum(jobs), exact)
                for pivot, preference in product(("first", "largest"), ("light", "pack")):
                    p = Policy(F(4, 3), F(2, 3), pivot, preference, False)
                    (plan, cost), _ = p.run(jobs)
                    self.assertEqual(len(plan), n)
                    self.assertLessEqual(lower_bound(jobs), exact)
                    self.assertGreaterEqual(cost, exact)
                    self.assertLessEqual(3 * cost, 4 * lower_bound(jobs))
