"""A second reviewed proof package, with no new Python semantics or dispatch."""
from itertools import product
from pathlib import Path
from unittest import TestCase

from core.analysis import declare_analysis
from core.contracts import declare_contract
from core.math import Diagnostic, load
from core.program import run
from core.wire import MODULE
from formal import family_graph as family, kernel
from frontends import family_evidence as evidence, task
from tests.p7.unweighted import PIN

ROOT = Path(__file__).resolve().parents[1]
DIR = ROOT/"examples/p7/priority"
PROFILE = "PriorityFamily.json"
APPROVED = "4c55dfe78c7ddf7673c558038ee314ca0e3cca3e256ea693970ae794d4efe2a2"


class Priority(TestCase):
    def test_same_entry_checks_both_outputs_and_all_demands(self):
        report, _ = evidence.review(MODULE.read(DIR/"task.json", "/task"), None, PIN, PROFILE, APPROVED)
        graph, = report["revisions"]
        self.assertEqual(graph["status"], "proved")
        self.assertEqual(graph["dependencies"][graph["theorem"]],
                         ["ORProof.Priority.prefixes", "ORProof.Priority.served", "ORProof.Priority.contract"])
        self.assertEqual(graph["dependencies"]["ORProof.Priority.contract"],
                         ["ORProof.Priority.prefixes", "ORProof.Priority.served"])
        self.assertEqual(graph["theorem"], "ORProof.Priority.sourceOptimal")
        self.assertEqual(report["task"]["proof"]["point"], dict(x=4, y=5))
        self.assertEqual(report["task"]["proof"]["checked_points"], 64)
        self.assertEqual(report["task"]["proof"]["family"], "open")
        self.assertEqual(report["acceptance"], "open")

    def test_smaller_second_lane_keeps_sample_and_loses_family(self):
        manifest = load(DIR/"task.json")
        docs = {k:task.source(ROOT, k, ref) for k, ref in manifest["imports"].items()}
        docs["program"] = docs["program"].replace("min(b, 7)", "min(b, 5)")
        manifest["imports"]["program"]["sha256"] = kernel.digest(docs["program"])
        modified = task.compile_task(None, manifest, documents=docs)
        proof = task.execute(None, manifest, [], documents=docs, prove=True, cold=True)
        self.assertEqual(proof["proof"]["point"], dict(x=4, y=5))
        self.assertEqual(proof["proof"]["status"], "proved")
        bundle = family.package(PROFILE, APPROVED)
        kernel.lake(kernel.ROOT, "build", *family.MODULES).check_returncode()
        result = family.graph(bundle, modified, proof["execution"], proof["proof"], proof["proof"]["toolchain"])
        self.assertEqual(result["status"], "open")
        self.assertIn("ORProof.Priority.served", result["failed_declarations"])
        self.assertNotIn("ORProof.Priority.checked", result["failed_declarations"])
        invalid = self.evaluate(modified, 0, 6, 6)
        self.assertEqual(invalid["status"], "counterexample")
        self.assertEqual(invalid["output"]["point"], dict(x=0, y=5))
        self.assertEqual(self.evaluate(task.compile_task(ROOT, load(DIR/"task.json")), 0, 6, 6)
                         ["output"]["point"], dict(x=0, y=6))

    def test_other_problem_cannot_claim_these_theorems(self):
        wrong = MODULE.read(ROOT/"examples/p7/rolling/pair-task.json", "/task")
        with self.assertRaises(Diagnostic) as failure:
            evidence.review(wrong, None, PIN, PROFILE, APPROVED)
        self.assertEqual(failure.exception.code, "E_SCOPE")

    def evaluate(self, current, a, b, capacity):
        data = current.instance.problem.bind(dict(a=a, b=b, capacity=capacity))
        contract = declare_contract(data.problem, self.contract, [data])
        analysis = declare_analysis(contract, self.analysis)
        execution = run(current.revision.program, analysis, data)
        self.assertEqual(len(execution["trace"]), 1)
        return execution

    @classmethod
    def setUpClass(cls):
        cls.contract = load(ROOT/"examples/contracts/decision.json")
        cls.analysis = load(DIR/"analysis.json")

    def test_exhaustive_decision_box_and_saturation_boundaries(self):
        current = task.compile_task(ROOT, load(DIR/"task.json"))
        for a,b,c in product(range(10), range(10), range(17)):
            with self.subTest(a=a, b=b, capacity=c):
                points = [(x,y) for x,y in product(range(8), repeat=2) if x <= a and y <= b and x+y <= c]
                best = max(2*x+y for x,y in points)
                execution = self.evaluate(current, a, b, c)
                self.assertEqual(execution["status"], "execution_checked")
                answer = execution["output"]["point"]
                x,y = answer["x"], answer["y"]
                self.assertIn((x,y), points)
                self.assertEqual(2*x+y, best)
