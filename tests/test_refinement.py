"""A theorem, generated executable and measured interpreter run have independent identities."""
from copy import deepcopy
import subprocess
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic
from core.program import explore, replay, run
from core.program.implementation import _environment
from formal import scalar_export
from formal.refinement import inspect
from library import move_export
from tests import test_loop_kernel as scalar
from tests import test_move_first as move


class Refinement(TestCase):
    def test_scalar_checked_export_and_changed_selector(self):
        for preference, actions, visits in (("delta", [1]*6, 7), ("0 - delta", [2]*3, 4)):
            p = scalar.compile_program(scalar.TEXT.replace("prefer delta", "prefer " + preference))
            r = inspect(scalar_export, p, scalar.HOST, instances=[{"capacity": 12}])
            self.assertEqual(r["status"], "kernel_export_checked", r["export"].get("log"))
            receipt = r["proof"]["receipt"]
            self.assertEqual(receipt["backend"]["status"], "proved")
            self.assertIn("(p : Inputs) : validInput p", receipt["backend"]["expected_type"])
            self.assertEqual(receipt["translations"]["core_to_lean"], "trusted")
            self.assertEqual(r["export"]["refinement"], "proved")
            self.assertEqual(r["export"]["selector"], p.selector)
            self.assertEqual(r["export"]["binary_refinement"], "open")
            self.assertEqual(r["export"]["cost"], "bounded_loop_head_visits")
            self.assertNotIn("sorryAx", str(r["export"]["axioms"]))
            self.assertEqual(r["python"]["refinement"], "open")
            sample = r["samples"][0]
            self.assertEqual(sample["comparison"], "matched")
            self.assertEqual(sample["lean_observation"],
                             dict(actions=actions, loop_head_visits=[visits], decision=[6]))
            self.assertEqual(sample["execution"]["selector"], None)
            self.assertEqual(sample["execution"]["implementation"]["default_selector"], p.selector)

    def test_vector_export_host_and_runtime_replay(self):
        p = move.compile_program()
        data = [{"n": 0, "p": []}, {"p": [2, 2, 2], "n": 3}, {"n": 4, "p": [1, 1, 1, 4]}]
        r = inspect(move_export, p, move.HOST, instances=data)
        self.assertEqual(r["status"], "kernel_export_checked", r["export"].get("log"))
        self.assertEqual(r["samples"][0]["lean_observation"]["loop_head_visits"], [0, 0])
        self.assertEqual(r["samples"][1]["lean_observation"]["decision"], [0, 1, 0])
        self.assertEqual(r["samples"][2]["lean_observation"]["decision"], [1, 1, 1, 0])
        self.assertEqual(r["python"]["evidence"], "differential")
        self.assertTrue(all(x["comparison"] == "matched" for x in r["samples"]))
        for d, sample in zip(data, r["samples"]):
            record = sample["execution"]
            self.assertEqual(replay(p, move.HOST, move.P.bind(d), record), record)
        current = inspect(move_export, p, move.HOST, supplied=r["export"]["source"].encode(),
                          instances=[{"n": 2, "p": [1]}], saved=r)
        self.assertEqual(current["replay"]["changed"], ["python", "samples", "status"])
        self.assertEqual(current["proof"]["program_theorem"], "proved")
        self.assertEqual(current["export"]["refinement"], "proved")
        self.assertEqual(current["samples"][0]["applicability"], "inapplicable")

    def test_replaced_artifact_never_checked_as_the_current_one(self):
        p = scalar.compile_program()
        old = inspect(scalar_export, p, scalar.HOST)
        source = old["export"]["source"]
        changed = source.replace("score s a := a", "score s a := -a")
        self.assertNotEqual(source, changed)
        with patch("formal.refinement.check_module", side_effect=AssertionError("external code executed")):
            r = inspect(scalar_export, p, scalar.HOST, supplied=changed.encode(), saved=old,
                        instances=[{"capacity": 12}])
        self.assertEqual(old["proof"], r["proof"])
        self.assertEqual(r["status"], "export_mismatch")
        self.assertNotEqual(r["export"]["id"], old["export"]["id"])
        self.assertEqual(r["export"]["refinement"], "open")
        self.assertIn("export", r["replay"]["changed"])
        self.assertEqual(r["samples"][0]["execution"]["status"], "execution_checked")
        self.assertEqual(r["samples"][0]["comparison"], "unknown")

    def test_equal_cost_does_not_hide_a_different_decision(self):
        p = move.compile_program()
        instance = move.P.bind(dict(n=3, p=[2]*3))
        leaves = explore(p, move.HOST, instance)["executions"]
        other = next(x for x in leaves if x["actions"] == [1, 0, 1])
        self.assertEqual(other["exit"]["objective"], 4)
        with patch("formal.refinement.run", return_value=other):
            result = inspect(move_export, p, move.HOST, instances=[instance])
        self.assertEqual(result["status"], "observation_mismatch")
        self.assertEqual(result["samples"][0]["differences"], ["actions", "decision"])
        self.assertEqual(result["export"]["refinement"], "proved")
        self.assertEqual(result["python"]["refinement"], "open")

    def test_no_choice_and_insufficient_fuel(self):
        source = scalar.TEXT.replace("    choose delta in range(3) where 1 <= delta and count + delta <= 7 "
                                     "and 2 * (count + delta) <= capacity prefer delta\n", "")
        p = scalar.compile_program(source.replace("count + delta", "count + 1"))
        r = inspect(scalar_export, p, scalar.HOST, fuel=60, instances=[{"capacity": 0}, {"capacity": 10}])
        self.assertEqual(r["export"]["refinement"], "proved", r["export"].get("log"))
        self.assertEqual(r["samples"][0]["comparison"], "matched")
        self.assertEqual(r["samples"][1]["reason"], "incomplete_execution")
        self.assertEqual(r["samples"][1]["execution"]["status"], "unknown")
        self.assertEqual(r["status"], "comparison_incomplete")

    def test_interpreter_replacement_and_legacy_record(self):
        p, t, i = scalar.compile_program(), scalar.HOST, scalar.P.bind(dict(capacity=9))
        original = run(p, t, i)
        old = deepcopy(original)
        old.pop("implementation")
        old["schema"] = "orproof.program-execution.v2"
        name, version, sources = _environment()
        with patch("core.program.implementation._environment", return_value=(name, version+"-changed", sources)):
            new = run(p, t, i)
            self.assertNotEqual(new["implementation"]["id"], original["implementation"]["id"])
            self.assertEqual(new["output"], original["output"])
            with self.assertRaisesRegex(Diagnostic, "/implementation"):
                replay(p, t, i, original)
            self.assertEqual(replay(p, t, i, old), old)

    def test_timeout_and_forged_receipt(self):
        p = scalar.compile_program()
        with patch("formal.refinement.check_module", side_effect=subprocess.TimeoutExpired("lake", 1)):
            r = inspect(scalar_export, p, scalar.HOST)
        self.assertEqual(r["proof"]["program_theorem"], "proved")
        self.assertEqual(r["export"]["refinement"], "unknown")
        r["export"]["refinement"] = "proved"
        r["python"]["refinement"] = "proved"
        with patch("formal.loops.build", side_effect=RuntimeError("other toolchain")):
            newer = inspect(scalar_export, p, scalar.HOST, saved=r)
        self.assertEqual(newer["proof"]["receipt"]["abstract"], r["proof"]["receipt"]["abstract"])
        self.assertEqual(newer["proof"]["receipt"]["backend"]["status"], "unknown")
        self.assertEqual(newer["export"]["refinement"], "open")
        self.assertEqual(newer["python"]["refinement"], "open")
        self.assertIn("proof", newer["replay"]["changed"])
