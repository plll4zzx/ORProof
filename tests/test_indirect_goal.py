"""An input vector used as an index is an obligation, never an implicit assumption."""
import json
from unittest import TestCase

from core.math import Diagnostic
from formal import family_goal, kernel
from frontends import task
from tests.test_family_goal import change, minimum


def indirect():
    _, manifest, docs = minimum()
    problem = json.loads(docs["problem"])
    problem.update(params={"m":"Nat", "n":"Nat", "order":["Vec","m","Nat"]}, assumptions=[], constraints=[],
                   decisions={"x":{"type":["Vec","n","Nat"], "domain":[0,1]}},
                   objective=["maximum","j","m",["-",["at","x",["at","order","j"]],2],0])
    plan = json.loads(docs["analysis"])
    plan["computation"]["observations"] = {k:dict(when="start", granularity="whole", provenance="input")
                                          for k in problem["params"]}
    docs.update(problem=json.dumps(problem), analysis=json.dumps(plan),
                instance='{"m":2,"n":3,"order":[2,0]}',
                program="program v1\n\nalgorithm Fill() implements host\n  state plan = fill(n, 0)\n  return x = plan\n")
    manifest["units"]["parameters"] = {k:"count" for k in problem["params"]}
    for name, source in docs.items():
        manifest["imports"][name]["sha256"] = kernel.digest(source)
    return task.compile_task(None, manifest, documents=docs)


class IndirectGoal(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        kernel.lake(kernel.ROOT, "build", "ORProof.FamilySource").check_returncode()
        cls.current = indirect()

    def test_missing_range_or_added_precondition_is_not_a_valid_solution(self):
        goal = family_goal.preview(self.current)
        obligation = "(∀ i : Nat, i < p0 → p2 i < p1) ∧"
        self.assertIn(obligation, goal["optimality"]["statement"])
        self.assertIn("FamilySource.maxI", goal["optimality"]["statement"])
        self.assertEqual(goal["family"], "open")
        for new in ("", obligation.replace("∧","→"), obligation.replace(" < p1"," ≤ p1")):
            with self.subTest(replacement=new):
                src = goal["source"].replace(obligation, new)
                status, _, log = kernel.audited_module(kernel.ROOT, src, ["ORProof.FamilyTask.aligned"])
                self.assertNotEqual(status, "accepted")
                self.assertIn("ORPROOF_INPUT", log)
        extra = """
open ORProof.FamilySource
theorem negative : maxI 2 (fun i => (i : Int) - 4) = -3 ∧ maxI 0 (fun _ => -8) = 0 :=
  by decide +kernel
theorem unbounded : ¬ ORProof.FamilyTask.typedGoal := by
  intro goal
  have bad := (goal 1 0 (fun _ => 0)).1 0 (by decide)
  exact Nat.not_lt_zero _ bad
run_cmd ORProof.audit `negative
run_cmd ORProof.audit `unbounded
"""
        status, _, log = kernel.audited_module(kernel.ROOT, goal["source"]+extra,
                                               ["ORProof.FamilyTask.aligned","negative","unbounded"])
        self.assertEqual(status, "accepted", log[-900:])

    def test_only_natural_parameter_indices_with_a_matching_axis(self):
        for edit in (lambda p:p["params"]["order"].__setitem__(1,"n"),
                     lambda p:p["params"]["order"].__setitem__(2,"Int"),
                     lambda p:p["objective"][3][1][2].__setitem__(1,"x"),
                     lambda p:p["objective"].__setitem__(-1,1)):
            with self.subTest(edit=edit), self.assertRaises(Diagnostic):
                family_goal.preview(change(self.current, "problem", edit))
