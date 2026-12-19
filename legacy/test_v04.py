"""Acceptance tests for inference, feedback and incremental checking."""
from copy import deepcopy
from fractions import Fraction as F
import importlib.util
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from orproof import load, main, Model
from orproof_core.export import schedule_program
from orproof_core.runtime import execute
from orproof_core.scheduling import PATTERN, Policy
from orproof_core.synthesis import derive_task, synthesize
from orproof_core.vc import compile_program

TASK = "tasks/derive.json"
CERTIFICATE = "results/derived-conditions.json"
PAIR = ["--data", "models/unit-pair.json"]
MODEL = "models/two_machines.orp"
PLACE = "algorithms/place.json"
BAD = "algorithms/place-unguarded.json"


def instance(jobs):
    return Model(PATTERN, {"p": list(jobs), "n": len(jobs)})


def tiny():
    obj = load(TASK)
    obj["evaluation"] = {"values": [0, 1, 2], "training": [0, 1, 2, 3], "held_out": [4]}
    return obj


class DerivationTests(unittest.TestCase):
    def test_no_supplied_inequalities(self):
        self.assertNotIn("conditions", load(TASK))
        r = main(["derive", TASK])
        self.assertEqual(r, load(CERTIFICATE))
        s = r["search"]
        self.assertEqual((s["rho"], s["threshold_interval"]), ("4/3", ["2/3"] * 2))
        self.assertEqual(
            [(c["intercept"], c["slope"]) for c in s["conditions"]],
            [("1", "0"), ("1", "1/2"), ("2", "-1")],
        )
        self.assertEqual(
            main(["derive", TASK, "--target", "3/2"])["search"]["threshold_interval"], ["1/2", "1"]
        )
        self.assertEqual(r["family_proof"], "open")

    def test_verify_without_elimination_or_training(self):
        with TemporaryDirectory() as d:
            dest = str(Path(d) / "derived.json")
            main(["derive", TASK, "--target", "4/3", "--out", dest])
            with patch("orproof_core.derive.project", side_effect=AssertionError), patch(
                "orproof_core.synthesis.train", side_effect=AssertionError
            ):
                r = main(["derive", TASK, "--target", "4/3", "--verify", dest])
                self.assertEqual((r["status"], r["scope"]), ("verified", "local_derivation"))
                with self.assertRaisesRegex(ValueError, "E_SCOPE"):
                    main(["derive", TASK, "--verify", dest])

    def test_forged_derivation(self):
        for alter in (
            lambda s: s["derivation"]["cases"].pop(),
            lambda s: s["derivation"]["cases"][1]["multipliers"].update(workload="-1/2"),
            lambda s: s["derivation"]["cases"][2]["multipliers"].pop("anchor"),
            lambda s: s["derivation"]["cases"][2]["premises"]["anchor"].update(a=-2),
            lambda s: s["derivation"]["cases"][0]["conclusion"].update(intercept="0"),
            lambda s: s["derivation"]["assumptions"].clear(),
            lambda s: s.update(threshold_interval=["0", "1"]),
            lambda s: s.update(rho="1"),
        ):
            r = load(CERTIFICATE)
            alter(r["search"])
            with self.assertRaisesRegex(ValueError, "E_PROJECTION"):
                derive_task(load(TASK), r)

    def test_unguarded_or_unsupported(self):
        for expr in (
            "True",
            "job <= cap",
            "h[machine] - job <= cap",
            "h[0] + job <= cap",
            "h[machine] * job <= cap",
            "job <= unknown",
        ):
            obj = tiny()
            obj["program"]["where"] = expr
            with self.assertRaisesRegex(ValueError, "E_GUARD|E_TYPE"):
                synthesize(obj)
        obj = tiny()
        obj["conditions"] = load("tasks/schedule.json")["conditions"]
        with self.assertRaisesRegex(ValueError, "E_SCHEMA"):
            synthesize(obj)

    def test_changed_guard_changes_execution_and_parameters(self):
        obj = tiny()
        obj["program"]["where"] = "job + h[machine] + job <= cap"
        r = synthesize(obj)
        spec = r["selected"]
        self.assertEqual((spec["rho"], spec["threshold"], spec["job_factor"]), ("11/5", "4/5", 2))
        policy = Policy.parse(spec)
        source = schedule_program(spec)
        self.assertIn("2 * p[j]", source["body"][0]["else"][2]["where"])
        with self.assertRaisesRegex(ValueError, "E_POLICY"):
            Policy.parse(dict(spec, rho="4/3"))
        for jobs in product((0, 1, 2), repeat=3):
            m = instance(jobs)
            program = compile_program(m, source)
            self.assertEqual(execute(m, program)["status"], "instance_verified")
            result = execute(m, program, "run")
            self.assertEqual(result["upper"], policy.run(jobs)[0][1])

    def test_input_order_removes_anchor(self):
        obj = tiny()
        obj["program"]["order"] = "input"
        r = synthesize(obj)
        self.assertEqual(
            r["search"]["conditions"], [{"name": "input", "intercept": "3/2", "slope": "0"}]
        )
        self.assertEqual(r["selected"]["threshold"], "1")
        obj["contract"]["rho"] = "4/3"
        r = synthesize(obj)
        self.assertEqual(r["status"], "unknown")
        self.assertNotIn("selected", r)
        self.assertEqual(r["search"]["feedback"]["status"], "reproduced")

    def test_multiple_guard_coefficients(self):
        for k in range(1, 9):
            obj = tiny()
            obj["program"]["where"] = f"h[machine] + {k} * job <= cap"
            s = derive_task(obj)["search"]
            self.assertEqual(F(s["rho"]), k + F(1, 2 * k + 1))
            self.assertEqual(F(s["threshold_interval"][0]), F(2 * k, 2 * k + 1))


class FeedbackTests(unittest.TestCase):
    def test_repair_before_ranking(self):
        result = main(["synthesize", TASK])
        self.assertEqual(result["status"], "candidate")
        self.assertEqual(result["training_cases"], 340)
        self.assertEqual(result["held_out"]["cases"], 5120)
        s = result["search"]
        f = s["feedback"]
        self.assertEqual(f["data"]["p"], [1, 1, 2])
        self.assertEqual(f["counterexample"]["actions"], [0, 1])
        self.assertTrue(f["counterexample"]["goal"].endswith(".enabled"))
        m = instance(f["data"]["p"])
        trial = compile_program(m, f["program"])
        self.assertEqual(
            execute(m, trial, "replay", witness=f["counterexample"])["status"], "reproduced"
        )
        self.assertEqual([c["regression"] for c in s["candidates"]], ["instance_verified"] * 4)
        fixed = compile_program(m, schedule_program(result["selected"]))
        self.assertEqual(execute(m, fixed)["status"], "instance_verified")
        self.assertEqual(result["selected"]["pivot"], "largest")

    def test_does_not_mine_held_out(self):
        obj = tiny()
        obj["evaluation"].update(training=[0, 1, 2], held_out=[3])
        feedback = synthesize(obj)["search"]["feedback"]
        self.assertEqual(feedback["status"], "no_witness_in_probe")
        self.assertNotIn("counterexample", feedback)

    def test_rejection_precedes_training(self):
        with patch("orproof_core.synthesis.check_trial", return_value={"status": "unknown"}), patch(
            "orproof_core.synthesis.baseline", side_effect=AssertionError
        ):
            result = synthesize(tiny())
            self.assertEqual(result["status"], "unknown")
            self.assertTrue(all(c["status"] == "rejected" for c in result["search"]["candidates"]))

    def test_contract_and_template_have_different_witnesses(self):
        obj = tiny()
        obj["contract"]["rho"] = "5/4"
        r = synthesize(obj)
        self.assertEqual(r["status"], "refuted")
        self.assertEqual(r["counterexample"]["jobs"], [2, 2, 2])
        obj["contract"]["reference"] = "optimum"
        r = synthesize(obj)
        self.assertEqual(r["status"], "unknown")
        self.assertNotIn("counterexample", r)

    def test_compare_requires_backend(self):
        with self.assertRaisesRegex(ValueError, "requires --smt"):
            main(["check", MODEL, BAD, "--compare", PLACE] + PAIR)


@unittest.skipUnless(importlib.util.find_spec("z3"), "optional z3-solver")
class IncrementalTests(unittest.TestCase):
    def test_three_edits_preserve_only_valid_implications(self):
        from orproof_core.smt import InductionSession

        m = instance([1, 1])
        session = InductionSession(m)
        good = compile_program(m, load(PLACE))
        first = session.check(good)
        self.assertEqual(first["status"], "valid")
        self.assertFalse(session.check(good)["incremental"]["rechecked"])
        bad = session.check(compile_program(m, load(BAD)))
        self.assertEqual(bad["status"], "open")
        repaired = session.check(good)
        self.assertEqual(repaired["status"], "valid")
        self.assertIn("loop.machine.0.preserve.cap", repaired["incremental"]["rechecked"])

    def test_removed_guard_still_refuted(self):
        result = main(["check", MODEL, BAD, "--smt", "--compare", PLACE] + PAIR)
        self.assertEqual(result["status"], "refuted")
        info = result["induction"]["incremental"]
        self.assertTrue(info["reused"])
        self.assertIn(result["failed"]["id"], info["rechecked"])
        self.assertIn(result["failed"]["id"], info["invalidated"])
        self.assertEqual(
            result["induction"]["goals"][result["failed"]["id"]]["status"], "countermodel"
        )

    def test_preference_only(self):
        from orproof_core.smt import induction

        old = load(PLACE)
        new = deepcopy(old)
        new["body"][1]["prefer"] = "-h[machine]"
        m = instance([1, 1])
        r = induction(m, compile_program(m, new), previous=compile_program(m, old))
        self.assertEqual(r["status"], "valid")
        self.assertEqual(
            r["incremental"]["rechecked"], ["loop.machine.0.score", "loop.machine.1.score"]
        )
        self.assertEqual(len(r["incremental"]["reused"]), len(r["goals"]) - 2)

    def test_countermodel_never_reused(self):
        from orproof_core.smt import induction

        m = instance([1, 1])
        bad = compile_program(m, load(BAD))
        r = induction(m, bad, previous=bad)
        invalid = {g for g, v in r["goals"].items() if v["status"] != "valid"}
        self.assertTrue(invalid)
        self.assertEqual(invalid, set(r["incremental"]["rechecked"]))
        other = instance([1, 2])
        with self.assertRaisesRegex(ValueError, "E_SCOPE"):
            induction(other, compile_program(other, load(BAD)), previous=bad)
