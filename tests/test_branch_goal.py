"""All-action goals must still cover nonpreferred paths on a new, scalar program."""
from unittest import TestCase

from core.math import Diagnostic
from formal import family_goal, family_graph, kernel
from frontends import task
from tests.test_family_goal import minimum


class BranchGoal(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        kernel.lake(kernel.ROOT, "build", *family_graph.MODULES).check_returncode()
        _, manifest, docs = minimum()
        docs["program"] = """program v1

algorithm Select() implements host
  state j = 0
  choose j in range(2) where j < 2 prefer j
  return x = a + j
"""
        manifest["imports"]["program"]["sha256"] = kernel.digest(docs["program"])
        cls.current = task.compile_task(None, manifest, documents=docs)

    def test_all_paths_generated_before_proof(self):
        with self.assertRaises(Diagnostic):
            family_goal.statement(self.current)
        preview = family_goal.preview(self.current)
        self.assertEqual(preview["family"], "open")
        target = preview["optimality"]["statement"]
        self.assertIn("StackPaths.Closed m true", target)
        self.assertIn("∃ r, ORProof.StackPaths.Walk m true", target)
        self.assertIn("∀ r, ORProof.StackPaths.Walk m true", target)
        self.assertNotIn("check m", target)
        for name in ("Walk", "Closed"):
            with self.subTest(weaken=name):
                op = "StackPaths."+name+" m "
                weak = preview["source"].replace(op+"true", op+"false")
                status, _, log = kernel.audited_module(kernel.ROOT, weak, ["ORProof.FamilyTask.aligned"])
                self.assertNotEqual(status, "accepted")
                self.assertIn("ORPROOF_INPUT", log)
