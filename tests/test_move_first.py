"""Universal list scheduling proof and destructive checks on the actual host and CFG."""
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
from frontends.analysis import inputs
from frontends.program_text import parse
from library.move_first import generate, verify

EX = Path(__file__).resolve().parents[1] / "examples"
TEXT = (EX / "program/move_first.orp").read_text(encoding="utf8")
HOST, _ = inputs(EX / "two_machines.json", EX / "analysis/b01.json", EX / "analysis/offline.json", [])
P = HOST.contract.problem


def compile_program(source=TEXT, problem=P):
    return lower(problem, parse(source)[0])


def host(problem=P, **options):
    contract = declare_contract(problem, dict(load(EX / "analysis/b01.json"), **options))
    return declare_analysis(contract, load(EX / "analysis/offline.json"))


class MoveFirst(TestCase):
    def test_universal_and_edge_executions(self):
        program = compile_program()
        graph, source = generate(program, HOST)
        report = verify(program, HOST, graph)
        self.assertEqual(report["status"], "kernel_loop_checked", report.get("log"))
        self.assertEqual(report["trust"]["implementation_refinement"], "open")
        self.assertEqual(report["trust"]["membership"], "open")
        self.assertEqual(graph["scope"]["program"], program.id)
        self.assertEqual(graph["scope"]["reference"], HOST.reference_id)
        self.assertEqual(set(report["axioms"]), {n["name"] for n in graph["nodes"]})
        self.assertNotIn("sorryAx", str(report["axioms"]))
        self.assertIn("∀ (n : Nat) (p : Vec)", source)
        self.assertIn("lowerBound n p = 0 → objective n p m = 0", source)
        self.assertIn("3 * objective n p m ≤ 4 * lowerBound n p", source)
        for jobs, score, paths in (([], 0, 1), ([0]*3, 0, 8), ([2]*3, 4, 4), ([1, 1, 1, 4], 4, 2),
                                   ([4, 5, 2, 2], 7, 2), ([2**100], 2**100, 2)):
            result = explore(program, HOST, P.bind(dict(n=len(jobs), p=jobs)))
            self.assertEqual(result["status"], "instance_checked")
            self.assertEqual(len(result["executions"]), paths)
            self.assertEqual({r["exit"]["objective"] for r in result["executions"]}, {score})

    def test_mutated_semantics_fail_in_lean(self):
        for old, new, goal in (
            ("2 * bound", "3 * bound", "scanOK"),
            ("j = i - 1", "j = i - 0", "orderOK"),
            ("load[machine] == best", "best <= load[machine]", "choicesOK"),
            ("+ p[j]", "+ p[j] + 1", "updateOK"),
            ("if a <= b", "if b <= a", "callOK"),
            ("fill(2, 0)", "fill(2, 1)", "initOK"),
        ):
            with self.subTest(goal=goal):
                result = verify(compile_program(TEXT.replace(old, new)), HOST)
                self.assertEqual(result["program_theorem"], "open")
                self.assertIn(goal, result["diagnostic_goals"], result["log"])

    def test_host_is_part_of_the_proof(self):
        g = load(EX / "analysis/b01.json")["guarantees"][0]
        obj = load(EX / "two_machines.json")
        obj["objective"] = 0
        for task in (host(guarantees=[dict(g, amount={"rat": [5, 4]})]),
                     host(guarantees=[dict(g, bound=1)]), host(declare(obj))):
            with self.subTest(task=task.id):
                result = verify(compile_program(problem=task.contract.problem), task)
                self.assertEqual(result["program_theorem"], "open")
                self.assertIn("postOK", result["diagnostic_goals"], result["log"])

    def test_unsupported_shapes_and_undefined_reads(self):
        for old, new in (("load[1]", "load[2]"), ("p[k]", "p[n]"), ("range(2)", "range(3)"),
                         ("i - 1", "i - 2"), ("plan[j]", "plan[i]"), ("n - i", "n - k"),
                         ("    update plan", "    if i == 0\n      return m = plan\n    update plan")):
            with self.subTest(source=new), self.assertRaisesRegex(Diagnostic, "E_ENCODING"):
                generate(compile_program(TEXT.replace(old, new)), HOST)
        with self.assertRaisesRegex(Diagnostic, "E_ENCODING"):
            generate(compile_program(), host(actions="fixed"))

    def test_replay_binding_and_missing_premises(self):
        program = compile_program()
        graph, source = generate(program, HOST)
        renamed = compile_program(TEXT.replace("machine", "processor"))
        self.assertEqual(generate(renamed, HOST), (graph, source))
        for name in ("permutationOK", "ledgerOK", "firstOK", "monotoneOK", "workOK", "capacityOK"):
            incomplete = deepcopy(graph)
            incomplete["nodes"] = [n for n in incomplete["nodes"] if n["name"] != name]
            with self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
                verify(program, HOST, incomplete)
        other = compile_program(TEXT.replace("prefer machine", "prefer 0"))
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            verify(other, HOST, graph)
        with patch("formal.loops.build", side_effect=subprocess.TimeoutExpired("lake", 1)):
            result = verify(program, HOST, graph)
            self.assertEqual((result["status"], result["program_theorem"]), ("unknown", "open"))
