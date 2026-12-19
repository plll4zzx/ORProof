"""Executable acceptance criteria for ORProof 0.3."""
import importlib.util
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from orproof import Model, load, main
from orproof_core.export import schedule_program
from orproof_core.runtime import execute
from orproof_core.scheduling import PATTERN, Policy
from orproof_core.vc import compile_program

MODEL = "models/two_machines.orp"
PLACE = "algorithms/place.json"
BAD = "algorithms/place-unguarded.json"
PACK = "algorithms/pack.json"
PAIR = ["--data", "models/unit-pair.json"]
TRACE = "results/unguarded-replay.json"


def instance(jobs):
    return Model(PATTERN, {"p": list(jobs), "n": len(jobs)})


def check(spec, jobs=(1, 1), contract=None):
    model = instance(jobs)
    return execute(model, compile_program(model, spec, contract))


class LanguageTests(unittest.TestCase):
    def test_requires_and_default_choice(self):
        spec = load(PLACE)
        spec["requires"] = {"positive": "n > 0"}
        report = check(spec, [])
        self.assertEqual(report["status"], "inapplicable")
        self.assertEqual(report["obligations"][0]["status"], "inapplicable")
        self.assertNotIn("counterexample", report)
        invalid = check(dict(spec, requires={"bad": "p[n] > 0"}))
        self.assertEqual(invalid["status"], "refuted")
        self.assertEqual(invalid["failed"]["source"], "requires/bad")
        del spec["body"][1]["where"]
        del spec["body"][1]["prefer"]
        self.assertEqual(check(spec)["counterexample"]["actions"], [0, 0])
        spec["requires"] = {"invalid": "i > 0"}
        with self.assertRaisesRegex(ValueError, "unbound"):
            check(spec)

    def test_two_models_and_generated_goals(self):
        for model, src in (("models/schedule.orp", PLACE), ("models/knapsack.orp", PACK)):
            result = main(["check", model, src])
            self.assertEqual(result["status"], "instance_verified")
            self.assertEqual(result["family_proof"], "open")
            goals = {g["id"]: g for g in result["obligations"]}
            self.assertEqual(len(goals), len(result["obligations"]))
            self.assertIn("loop.rank", goals)
            self.assertIn("exit.feasible", goals)
            self.assertTrue(any(k.endswith(".enabled") for k in goals))
            self.assertTrue(any(k.endswith(".decrease") for k in goals))
            self.assertTrue(all(g["status"] in ("checked", "unreachable") for g in goals.values()))
        self.assertGreater(goals["loop.then.return.feasible"]["visits"], 0)
        self.assertEqual(main(["run", "models/knapsack.orp", PACK])["lower"], 12)
        self.assertEqual(main(["run", "models/schedule.orp", PLACE])["upper"], 7)

    def test_guard_mutation_and_replay(self):
        self.assertEqual(main(["run", MODEL, BAD] + PAIR)["status"], "optimal")
        valid = main(["check", MODEL, PLACE] + PAIR)
        bad = main(["check", MODEL, BAD] + PAIR)
        self.assertEqual(valid["status"], "instance_verified")
        self.assertEqual(bad["status"], "refuted")
        self.assertEqual(bad["failed"]["id"], "loop.machine.0.preserve.cap")
        self.assertIn("put(h, 0", bad["failed"]["prove"])
        self.assertEqual(bad["counterexample"], load(TRACE))
        self.assertEqual(bad["counterexample"]["actions"], [0, 0])
        changed = [
            g["prove"]
            for r in (valid, bad)
            for g in r["obligations"]
            if g["id"].endswith(".enabled")
        ]
        self.assertNotEqual(changed[0], changed[1])
        again = main(["replay", MODEL, BAD, TRACE] + PAIR)
        self.assertEqual(again["status"], "reproduced")
        self.assertEqual(again["failed"], bad["failed"])

    def test_wrong_context_or_actions_cannot_replay(self):
        for args in (
            [MODEL, PLACE, TRACE] + PAIR,
            ["models/schedule.orp", BAD, TRACE],
            [MODEL, BAD, TRACE, "--contract", "contracts/makespan.json"] + PAIR,
        ):
            with self.assertRaisesRegex(ValueError, "E_SCOPE"):
                main(["replay"] + args)
        m = instance([1, 1])
        p = compile_program(m, load(BAD))
        for acts in ([0], [0, 1], [0, 0, 0], [False, 0], [1, 1], [0, 9]):
            with self.assertRaisesRegex(ValueError, "E_REPLAY"):
                execute(m, p, "replay", witness=dict(load(TRACE), actions=acts))
        with self.assertRaisesRegex(ValueError, "E_SCOPE"):
            execute(instance([1, 2]), p)

    def test_host_contract_is_independent(self):
        spec = load(BAD)
        spec["ensures"] = {}
        del spec["invariant"]["cap"]
        self.assertEqual(check(spec)["status"], "instance_verified")
        report = check(spec, contract=load("contracts/makespan.json"))
        self.assertEqual(report["failed"]["id"], "exit.contract.quality")
        with self.assertRaisesRegex(ValueError, "unbound"):
            check(spec, contract={"schema": "orproof.goal.v1", "ensures": {"bad": "i == n"}})

    def test_stuck_and_decrease(self):
        spec = load(PLACE)
        spec["body"][1]["where"] = "h[machine] + job <= B"
        report = check(spec, [1, 1, 2])
        self.assertEqual(report["failed"]["id"], "loop.machine.enabled")
        self.assertEqual(report["counterexample"]["actions"], [0, 1])
        spec = load(PLACE)
        spec["decreases"] = "n"
        self.assertEqual(check(spec)["failed"]["id"], "loop.machine.0.decrease")
        spec["decreases"] = "-1"
        self.assertEqual(check(spec)["failed"]["id"], "loop.rank")

    def test_zero_empty_and_budget(self):
        for jobs in ([], [0, 0], [1, 0, 1]):
            self.assertEqual(check(load(PLACE), jobs)["status"], "instance_verified")
        r = main(["check", MODEL, PLACE, "--max-states", "1"] + PAIR)
        self.assertEqual(r["status"], "unknown")
        self.assertTrue(all(g["status"] == "open" for g in r["obligations"]))
        with self.assertRaisesRegex(ValueError, "E_BUDGET"):
            main(["check", MODEL, PLACE, "--max-states", "-1"] + PAIR)
        with self.assertRaisesRegex(ValueError, "E_GOAL"):
            main(["check", MODEL, PLACE, "--decide"] + PAIR)

    def test_immutable_parallel_update_and_late_let(self):
        spec = load(PLACE)
        spec["body"][2]["update"] = dict(reversed(list(spec["body"][2]["update"].items())))
        spec["body"].extend([{"let": "j", "value": "i-1"}, {"update": {"i": "j+1"}}])
        self.assertEqual(check(spec)["status"], "instance_verified")
        spec["body"][2]["update"]["plan"] = "put(plan, i, 1-machine)"
        self.assertTrue(check(spec)["failed"]["id"].endswith("preserve.accounting"))

    def test_undefined_operations_and_shape(self):
        for expression in ("p[-1]", "p[n]", "dot([0],p)", "len(fill(-1,0))"):
            spec = load(PLACE)
            spec["body"][0]["value"] = expression
            self.assertEqual(check(spec)["failed"]["source"], "body/0")
        spec = load(PLACE)
        spec["body"][1]["prefer"] = "p[n] if machine == 1 else 0"
        self.assertEqual(check(spec)["failed"]["id"], "loop.machine.1.score")
        spec["body"][1]["where"] = "machine == 0"
        self.assertEqual(check(spec, [1])["status"], "instance_verified")
        spec = load(PLACE)
        spec["state"]["scratch"] = "[]"
        spec["body"].append({"update": {"scratch": "[0]"}})
        self.assertTrue(check(spec)["failed"]["id"].endswith("length.scratch"))

    def test_type_and_closed_expression_errors(self):
        for exp in (
            "True",
            "p",
            "p[i].real",
            "unknown",
            "__import__('os')",
            "1/2",
            "int(i)",
            "p[:]",
        ):
            spec = load(PLACE)
            spec["body"][0]["value"] = exp
            with self.assertRaisesRegex(ValueError, "E_TYPE"):
                check(spec)
        for stmt in (
            {"choose": "i", "in": [0], "where": True, "prefer": 0},
            {"choose": "m", "in": [0, False], "where": True, "prefer": 0},
            {"update": {"p": "plan"}},
            {"update": {"i": False}},
            {"exec": "anything"},
        ):
            spec = load(PLACE)
            spec["body"] = [stmt]
            with self.assertRaises(ValueError):
                check(spec)

    def test_initial_and_model_exit_checks(self):
        spec = load(PLACE)
        spec["state"]["i"] = -1
        self.assertEqual(check(spec)["failed"]["id"], "init.cursor")
        spec = load(PLACE)
        spec["return"] = "fill(n,2)"
        self.assertEqual(check(spec)["failed"]["id"], "exit.feasible")
        spec["body"] = [{"return": "[]"}]
        self.assertEqual(check(spec)["failed"]["id"], "loop.return.feasible")

    def test_program_export_and_cli_artifacts(self):
        with TemporaryDirectory() as tmp:
            src, cert, example = [
                str(Path(tmp) / s) for s in ("a.json", "proof.json", "replay.json")
            ]
            main(["synthesize", "tasks/schedule.json", "--program-out", src])
            self.assertEqual(load(src), load("algorithms/synthesized-program.json"))
            main(["check", MODEL, BAD, "--counterexample-out", example] + PAIR)
            self.assertEqual(load(example), load(TRACE))
            self.assertEqual(main(["replay", MODEL, BAD, example] + PAIR)["status"], "reproduced")
            self.assertEqual(main(["check", MODEL, src] + PAIR)["status"], "instance_verified")
            result = main(["run", MODEL, src, cert] + PAIR)
            self.assertEqual(main(["verify", MODEL, cert] + PAIR)["point"], result["point"])
            with self.assertRaises(FileExistsError):
                main(["run", MODEL, src, cert] + PAIR)

    def test_export_matches_library(self):
        cases = [
            (),
            (0,),
            (1, 1, 1, 1, 3),
            (3, 3, 2, 2, 2),
            (1, 1, 1, 3, 2),
            (2, 0, 3, 4),
            (1, 1, 2),
        ]
        for pivot, prefer, guard in product(("largest", "first"), ("pack", "light"), (False, True)):
            spec = dict(
                load("algorithms/synthesized.json"), pivot=pivot, preference=prefer, nonworse=guard
            )
            policy = Policy.parse(spec)
            program = schedule_program(spec)
            for jobs in cases:
                m = instance(jobs)
                compiled = compile_program(m, program)
                r = execute(m, compiled, "run")
                (plan, value), _ = policy.run(jobs)
                self.assertEqual(tuple(r["point"].values()), plan)
                self.assertEqual(r["upper"], value)
                self.assertEqual(execute(m, compiled)["status"], "instance_verified")


@unittest.skipUnless(importlib.util.find_spec("z3"), "optional z3-solver")
class SMTTests(unittest.TestCase):
    def test_inductive_checks(self):
        for model, prog in (("models/schedule.orp", PLACE), ("models/knapsack.orp", PACK)):
            result = main(["check", model, prog, "--smt"])
            self.assertEqual(result["induction"]["status"], "valid")
            self.assertEqual(
                set(result["induction"]["goals"]), {g["id"] for g in result["obligations"]}
            )
        bad = main(["check", MODEL, BAD, "--smt"] + PAIR)
        self.assertEqual(bad["induction"]["goals"][bad["failed"]["id"]]["status"], "countermodel")

    def test_abstract_countermodel_is_not_a_trace(self):
        from orproof_core.smt import induction

        spec = load(PLACE)
        del spec["invariant"]["accounting"]
        m = instance([1, 1])
        p = compile_program(m, spec)
        self.assertEqual(execute(m, p)["status"], "instance_verified")
        self.assertEqual(induction(m, p)["goals"]["exit.ensures.cache"]["status"], "countermodel")
