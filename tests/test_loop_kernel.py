"""Replay checks for host-derived universal goals. No stored verdict is evidence."""
from copy import deepcopy
from pathlib import Path
import subprocess
from unittest import TestCase
from unittest.mock import patch

from core.analysis import declare_analysis
from core.contracts import declare_contract
from core.math import Diagnostic, load
from core.problem import declare
from core.program import explore, lower
from formal.loops import generate, validate_graph, verify
from frontends.analysis import inputs
from frontends.program_text import parse

EX = Path(__file__).resolve().parents[1] / "examples"
TEXT = (EX / "program/increments.orp").read_text(encoding="utf8")
HOST, _ = inputs(EX / "step_capacity.json", EX / "contracts/family_optimal.json",
                 EX / "analysis/increments.json", [])
P = HOST.contract.problem


def compile_program(source=TEXT, problem=P):
    return lower(problem, parse(source)[0])


class LoopKernel(TestCase):
    def test_scalar_helper_and_unused_locals_keep_original_proof_subject(self):
        raw, _ = parse(TEXT)
        raw["procedures"].append(dict(name="Initial", params=[["v", "Nat"]], result="Nat",
                                      requires=[], ensures=[["==", "result", "v"]], decreases=None,
                                      body=[["return", "v"]]))
        raw["body"][0][2] = "seed"
        raw["body"].insert(0, ["call", "seed", "Initial", [0]])
        raw["body"][3][4].insert(1, ["let", "unused", ["+", "delta", 1]])
        modified = lower(P, raw)
        result = verify(modified, HOST)
        self.assertEqual(result["status"], "kernel_loop_checked", result.get("log"))
        scope = result["graph"]["scope"]
        self.assertEqual(scope["program"], modified.id)
        self.assertEqual(scope["flow"]["original"], [1, 2, 3, 4, 6, 7])
        self.assertEqual([r["rule"] for r in scope["flow"]["reductions"]], ["inline_scalar", "unused_scalar"])
        with self.assertRaises(Diagnostic):
            verify(compile_program(), HOST, result["graph"])
        raw["body"][3][4][1][2] = ["ceil_div", 1, 0]
        with self.assertRaisesRegex(Diagnostic, "E_ENCODING"):
            generate(lower(P, raw), HOST)

    def test_universal_optimality_with_all_choices(self):
        program = compile_program()
        report = verify(program, HOST)
        self.assertEqual(report["status"], "kernel_loop_checked", report.get("log"))
        self.assertEqual(report["program_theorem"], "proved")
        self.assertEqual(report["trust"]["implementation_refinement"], "open")
        graph = report["graph"]
        self.assertEqual(set(report["axioms"]), {node["name"] for node in graph["nodes"]})
        self.assertNotIn("sorryAx", str(report["axioms"]))
        self.assertIn("∀ y, feasible p y → cost p y ≤ cost p x", report["target_source"])
        self.assertEqual(graph["scope"]["actions"], "all")
        self.assertEqual(graph["scope"]["domain"], "family")
        for capacity in (0, 1, 2, 3, 4, 7, 10, 13, 14, 19, 2**100):
            result = explore(program, HOST, P.bind(dict(capacity=capacity)))
            self.assertEqual(result["status"], "instance_checked")
            self.assertEqual({r["exit"]["objective"] for r in result["executions"]}, {min(7, capacity//2)})
            if capacity >= 4:
                self.assertGreater(len(result["executions"]), 1)

    def test_reject_zero_step_missing_action_and_wrong_exit(self):
        for old, new, failed in (("1 <= delta", "0 <= delta", "decreaseOK"),
                                 ("1 <= delta", "3 <= delta", "enabledOK"),
                                 ("return x = count", "return x = 0", "exitOK"),
                                 ("count + delta\n", "count + delta + 1\n", "preserveOK")):
            with self.subTest(rule=failed):
                changed = compile_program(TEXT.replace(old, new))
                report = verify(changed, HOST)
                self.assertEqual(report["program_theorem"], "open")
                self.assertIn(failed, report["diagnostic_goals"], report["log"])
                self.assertNotEqual(report["status"], "kernel_loop_checked")

    def test_missing_goal_cycles_false_verdict_and_scope(self):
        p = compile_program()
        graph, _ = generate(p, HOST)
        for edit, code in (("self", "E_CYCLE"), ("mutual", "E_CYCLE"), ("drop", "E_COVERAGE"),
                           ("label", "E_UNKNOWN"), ("formula", "E_EVIDENCE"), ("scope", "E_EVIDENCE")):
            g = deepcopy(graph)
            if edit == "self":
                g["nodes"][0]["dependencies"] = ["initOK"]
            if edit == "mutual":
                g["nodes"][0]["dependencies"] = ["checkedLoop"]
            if edit == "drop":
                g["nodes"].pop()
            if edit == "label":
                g["nodes"][0]["status"] = "proved"
            if edit == "formula":
                g["nodes"][0]["formula"] = "True"
            if edit == "scope":
                g["scope"]["program"] = "stale"
            with self.subTest(edit=edit), self.assertRaisesRegex(Diagnostic, code):
                validate_graph(g, graph)
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            verify(compile_program(TEXT.replace("prefer delta", "prefer 0")), HOST, graph)
        with self.assertRaisesRegex(Diagnostic, "E_TYPE"):
            verify(p, HOST, None)
        other = declare(dict(load(EX / "step_capacity.json"), direction="minimize"))
        with self.assertRaisesRegex(Diagnostic, "E_SUBJECT"):
            generate(compile_program(TEXT, other), HOST)
        with patch("formal.loops.build", side_effect=subprocess.TimeoutExpired("lake", 1)) as backend:
            result = verify(p, HOST, graph)
            backend.assert_called_once()
            self.assertEqual((result["status"], result["program_theorem"]), ("unknown", "open"))

    def test_binding_and_unsupported_fragments(self):
        p = compile_program()
        for options in (dict(actions="fixed"), dict(steps=100), dict(guarantees=[dict(kind="ratio",
                        amount=2, reference="optimum")])):
            contract = declare_contract(P, dict(load(EX / "contracts/family_optimal.json"), **options))
            t = declare_analysis(contract, load(EX / "analysis/increments.json"))
            with self.assertRaisesRegex(Diagnostic, "E_ENCODING"):
                generate(p, t)
        for source in (TEXT.replace("range(3)", "range(capacity)"),
                       TEXT.replace("count + delta\n", "count * delta\n"),
                       TEXT.replace("    update", "    ?change\n    update"),
                       TEXT.replace("    update", "    if true\n      return x = 0\n    update")):
            with self.assertRaisesRegex(Diagnostic, "E_ENCODING"):
                generate(compile_program(source), HOST)

    def test_deterministic_loop_parallel_renaming(self):
        source = TEXT.replace("    choose delta in range(3) where 1 <= delta and count + delta <= 7 "
                              "and 2 * (count + delta) <= capacity prefer delta\n", "")
        source = source.replace("count + delta", "count + 1, delta = count")
        p = compile_program(source)
        renamed = compile_program(source.replace("count", "position").replace("delta", "old"))
        self.assertEqual(generate(p, HOST), generate(renamed, HOST))
        r = verify(p, HOST)
        self.assertEqual(r["status"], "kernel_loop_checked", r.get("log"))
