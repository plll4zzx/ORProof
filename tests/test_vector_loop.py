"""Domain-independent vector proof gates."""
from copy import deepcopy
from dataclasses import replace
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic
from core.program import lower, run
from formal import vector
from frontends.analysis import inputs
from frontends.program_text import parse

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT/"examples"
PATHS = [EX/"initialize.json", EX/"contracts/family_optimal.json",
         EX/"analysis/initialize.json", EX/"program/initialize.orp"]
TASK, _ = inputs(*PATHS[:3], [])
TEXT = PATHS[-1].read_text(encoding="utf8")
LIB = [ROOT/"library/Initialize.lean"]
CREDIT, _ = inputs(EX/"credit.json", PATHS[1], EX/"analysis/credit.json", [])
TRANSFER = (EX/"program/credit.orp").read_text(encoding="utf8")
CREDIT_LIB = [ROOT/"library/Credit.lean"]


def program(text=TEXT):
    return lower(TASK.contract.problem, parse(text)[0])


class VectorProof(TestCase):
    def test_rational_parallel_writes_and_conditional_readback(self):
        p = lower(CREDIT.contract.problem, parse(TRANSFER)[0])
        report = vector.verify(p, CREDIT, CREDIT_LIB)
        self.assertEqual(report["program_theorem"], "proved", report.get("log"))
        self.assertIn("0 < p.scale", report["target_source"])
        self.assertIn("(p.scale : Int)", report["target_source"])
        for values in ([{"rat": [2, 3]}, {"rat": [3, 7]}], [0], [1]):
            record = run(p, CREDIT, CREDIT.contract.problem.bind(dict(n=len(values), w=values)))
            self.assertEqual(record["status"], "execution_checked")
            self.assertEqual(record["output"]["point"]["x"], [1]+[0]*(len(values)-1))
        broken = lower(CREDIT.contract.problem, parse(TRANSFER.replace("paid[a] = balance[a]",
                                                                     "paid[a] = rat(0, 1)"))[0])
        self.assertEqual(vector.verify(broken, CREDIT, CREDIT_LIB)["program_theorem"], "open")
        trace = run(broken, CREDIT, CREDIT.contract.problem.bind(dict(n=1, w=[{"rat": [2, 3]}])))
        self.assertEqual(trace["diagnostic"]["code"], "E_RANK")

    def test_unsafe_scaling_and_conditional_writes(self):
        for expr in ("balance[a] * balance[a]", "rat(1, 2)"):
            text = TRANSFER.replace("prefer balance[a]", "prefer "+expr)
            with self.assertRaisesRegex(Diagnostic, "E_ENCODING"):
                vector.definitions(lower(CREDIT.contract.problem, parse(text)[0]), CREDIT)
        raw = TRANSFER.replace("update marked[a]", "update marked[n]")
        bad = lower(CREDIT.contract.problem, parse(raw)[0])
        self.assertIn("p.i0 < p.i0", vector.definitions(bad, CREDIT))
        self.assertEqual(vector.verify(bad, CREDIT, CREDIT_LIB)["program_theorem"], "open")
        extra = TRANSFER.replace("update marked[a] = 1", "update marked[a] = 1\n    else\n      update marked[a] = 0")
        with self.assertRaisesRegex(Diagnostic, "E_ENCODING"):
            vector.definitions(lower(CREDIT.contract.problem, parse(extra)[0]), CREDIT)

    def test_renaming_and_total_unused_bindings_preserve_goals(self):
        shifted = TEXT.replace("slots", "cells").replace("  state cells", "  let k = n + 1\n  state cells")
        shifted = shifted.replace("    choose", "    let unused = n\n    choose")
        before, source = vector.generate(program(), TASK, LIB)
        after, revised = vector.generate(program(shifted), TASK, LIB)
        self.assertEqual(source, revised)
        self.assertNotEqual(before["scope"]["program"], after["scope"]["program"])
        paths = {node["name"]: node["path"] for node in after["nodes"]}
        self.assertEqual(paths["vectorEnabled"], "/body/3/4/1")
        for bad in (shifted.replace("unused = n", "unused = cells[n]"), shifted.replace("prefer a", "prefer k")):
            with self.assertRaisesRegex(Diagnostic, "E_ENCODING"):
                vector.definitions(program(bad), TASK)

    def test_generated_loop_and_scope(self):
        p = program()
        report = vector.verify(p, TASK, LIB)
        self.assertEqual(report["program_theorem"], "proved", report["log"])
        receipt = report["receipt"]
        self.assertEqual(receipt["abstract"]["program"], p.id)
        self.assertEqual(receipt["translations"]["python_to_lean"], "open")
        self.assertIn("VectorGoal.dataSafe", receipt["backend"]["expected_type"])
        self.assertEqual(len(report["axioms"]), 8)
        self.assertIn("checkedVector", report["axioms"])
        for size in (1, 2, 7):
            result = run(p, TASK, TASK.contract.problem.bind(dict(n=size)))
            self.assertEqual(result["status"], "execution_checked")
            self.assertEqual(result["output"]["point"]["x"], [1]+[0]*(size-1))

    def test_damaged_update_breaks_decrease(self):
        broken = program(TEXT.replace("slots[a] = 1", "slots[a] = 0"))
        report = vector.verify(broken, TASK, LIB)
        self.assertEqual(report["program_theorem"], "open")
        self.assertTrue(report["library_errors"], report["log"])
        self.assertEqual(report["library_errors"][0]["file"], "Initialize.lean")
        run_ = run(broken, TASK, TASK.contract.problem.bind(dict(n=3)))
        self.assertEqual(run_["diagnostic"]["code"], "E_RANK")

    def test_partial_reads_in_score_or_dead_initializer_cannot_be_erased(self):
        p = program(TEXT.replace("prefer a", "prefer slots[n]"))
        self.assertIn("p.i0 < p.i0", vector.definitions(p, TASK))
        self.assertEqual(vector.verify(p, TASK, LIB)["program_theorem"], "open")
        dead = program(TEXT.replace("state a = 0", "state a = slots[n]"))
        with self.assertRaisesRegex(Diagnostic, "E_ENCODING"):
            vector.definitions(dead, TASK)

    def test_no_proof_from_scope_or_dependency_edits(self):
        p = program()
        graph, _ = vector.generate(p, TASK, LIB)
        changed = program(TEXT.replace("prefer a", "prefer 0"))
        with patch("formal.loops.build", side_effect=AssertionError):
            for key in ("library", "target_sha256", "reference", "computation", "program"):
                fake = deepcopy(graph)
                fake["scope"][key] = "fake"
                with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                    vector.verify(p, TASK, LIB, fake)
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                vector.verify(changed, TASK, LIB, graph)
            with self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
                vector.verify(p, TASK, LIB, dict(graph, nodes=graph["nodes"][1:]))

    def test_incompatible_hosts_and_libraries(self):
        p = program()
        for task in (replace(TASK, trust="exact_finite"),
                     replace(TASK, contract=replace(TASK.contract, actions="fixed")),
                     replace(TASK, contract=replace(TASK.contract, steps=3))):
            with self.assertRaisesRegex(Diagnostic, "E_ENCODING"):
                vector.definitions(p, task)
        with self.assertRaisesRegex(Diagnostic, "E_PERMISSION"):
            vector.generate(p, TASK, [ROOT/"formal/ORProof/Indexed.lean"])
        with self.assertRaisesRegex(Diagnostic, "E_ENCODING"):
            vector.generate(p, TASK, [])
        with self.assertRaisesRegex(Diagnostic, "E_ENCODING"):
            vector.definitions(program(TEXT.replace("invariant slots[0] <= 1", "invariant a <= n")), TASK)

    def test_cli_replays_host_source_not_cached_result(self):
        cmd = [sys.executable, "-B", "-m", "frontends.program", *map(str, PATHS),
               "--dialect", "orproof.program.text.v1"]
        output = json.loads(subprocess.check_output([*cmd, "--vector-goals"], cwd=ROOT))
        self.assertEqual(output["program_theorem"], "open")
        self.assertIn("structure Evidence", output["target_source"])
        graph, _ = vector.generate(program(), TASK, LIB)
        with TemporaryDirectory() as tmp:
            file = Path(tmp)/"saved.json"
            file.write_text(json.dumps(dict(schema="orproof.loop-report.v1", graph=graph, status="unknown",
                                            target_source="discard me")))
            replay = json.loads(subprocess.check_output([*cmd, "--reviewed-lemma", str(LIB[0]),
                                                        "--replay-proof", str(file)], cwd=ROOT))
        self.assertEqual(replay["program_theorem"], "proved")
        self.assertNotIn("discard me", replay["target_source"])
        self.assertEqual(replay["graph"], json.loads(json.dumps(graph)))
