from copy import deepcopy
from pathlib import Path
import unittest

from core.math import Diagnostic, load
from core.math.structure import declare_rule, declare_structure
from formal.kernel import ROOT, build, check_module
from formal.structures import check_rule, render

EX = Path(__file__).resolve().parents[1] / "examples/structures"


class StructureTests(unittest.TestCase):
    def setUp(self):
        self.spec = load(EX / "distance.json")
        self.structure = declare_structure(self.spec)
        self.theorem = load(EX / "shortcut.json")
        self.rule = declare_rule(self.structure, self.theorem)
        self.data = load(EX / "line.json")
        self.instance = self.structure.bind(self.data)

    def test_uninterpreted_law_not_needed_for_execution(self):
        raw = declare_structure(dict(self.spec, laws={}))
        instance = raw.bind(self.data)
        self.assertEqual(instance.call("distance", 0, 2), 2)
        with self.assertRaisesRegex(Diagnostic, "E_MISSING_LAW"):
            declare_rule(raw, self.theorem)
        with self.assertRaisesRegex(Diagnostic, "E_SUBJECT"):
            render(self.rule, instance)
        with self.assertRaisesRegex(Diagnostic, "E_NOT_EXECUTABLE"):
            instance.call("triangle", 0, 1, 2)

    def test_table_and_binders(self):
        with self.assertRaisesRegex(Diagnostic, "E_INDEX"):
            self.instance.call("distance", 0, -1)
        self.data["tables"]["distance"][1].pop()
        with self.assertRaisesRegex(Diagnostic, "E_SHAPE"):
            self.structure.bind(self.data)
        self.assertEqual(self.instance.call("distance", 1, 2), 1)
        self.theorem["uses"][0]["at"][0] = "z"
        with self.assertRaisesRegex(Diagnostic, "E_UNBOUND"):
            declare_rule(self.structure, self.theorem)

    def test_indexed_encoding(self):
        renamed = deepcopy(self.spec)
        law = renamed["laws"]["triangle"]
        law["forall"][0] = "first"
        law["body"][1][2] = "first"
        law["body"][2][1][2] = "first"
        self.assertEqual(self.structure.id, declare_structure(renamed).id)
        with self.assertRaisesRegex(Diagnostic, "E_NAME"):
            declare_structure(dict(self.spec, operations={"bad\n#eval 0": 2}))

    def test_generic_and_applied_proofs(self):
        generic = check_rule(self.rule)
        self.assertEqual(generic["status"], "conditional", generic.get("log"))
        self.assertFalse(generic["capabilities"]["executable_operations"])
        applied = check_rule(self.rule, self.instance)
        self.assertEqual(applied["status"], "instantiated", applied.get("log"))
        self.assertEqual(set(applied["axioms"]), {"abstractRule", "property0", "appliedRule"})
        self.assertTrue(applied["capabilities"]["kernel_checked"])
        self.assertFalse(applied["capabilities"]["theorem_is_program"])
        self.assertNotEqual(generic["target_sha256"], applied["target_sha256"])

    def test_law_failure_and_replay(self):
        bad = self.structure.bind(load(EX / "violating.json"))
        self.assertNotEqual(self.instance.id, bad.id)
        report = check_rule(self.rule, bad)
        self.assertEqual(report["status"], "refuted_law")
        self.assertEqual(report["diagnostic"]["counterexample"]["arguments"], [0, 1, 2])
        # Even without Python's early diagnostic, Lean must reject this table.
        build(ROOT)
        status, _, log = check_module(ROOT, *render(self.rule, bad))
        self.assertNotEqual(status, "accepted")
        self.assertIn("decide", log)

    def test_changed_claim_and_premise(self):
        self.theorem["conclusion"]["body"][0] = "=="
        false_rule = declare_rule(self.structure, self.theorem)
        self.assertNotEqual(false_rule.id, self.rule.id)
        self.assertFalse(check_rule(false_rule, self.instance)["capabilities"]["kernel_checked"])
        # Same name, vacuous premise. Finite examples still satisfy the shortcut.
        self.spec["laws"]["triangle"]["body"] = ["==", 0, 0]
        weaker = declare_structure(self.spec)
        rule = declare_rule(weaker, load(EX / "shortcut.json"))
        result = check_rule(rule, weaker.bind(self.data))
        self.assertFalse(result["capabilities"]["kernel_checked"])
        self.assertIn("omega", result["log"])

    def test_second_structure(self):
        structure = declare_structure(dict(schema="orproof.structure.v1",
                                           operations={"a": 1, "b": 1}, laws={
            "order": {"forall": ["i"], "body": ["<=", ["call", "a", "i"], ["call", "b", "i"]]}
        }))
        rule = declare_rule(structure, dict(schema="orproof.theorem.v1",
            uses=[dict(law="order", at=["u"])], conclusion={
                "forall": ["u"], "body": ["<=", ["call", "a", "u"], ["+", 2, ["call", "b", "u"]]]}))
        instance = structure.bind(dict(schema="orproof.structure-instance.v1", size=2,
                                       tables={"a": [0, 3], "b": [1, 3]}))
        report = check_rule(rule, instance)
        self.assertEqual(report["status"], "instantiated", report.get("log"))

    def test_existence_is_not_a_solver(self):
        build(ROOT)
        source = """import ORProof.Optimization
open ORProof
def wrong (p : Optimization Nat Nat Nat) (i : Nat) (h : p.HasOptimum i) : Nat := h
run_cmd ORProof.audit `wrong
"""
        # Empty audit lists are rejected before Lean can check either example.
        self.assertEqual(check_module(ROOT, source, [])[0], "incomplete_audit")
        status, _, log = check_module(ROOT, source, ["wrong"])
        self.assertEqual(status, "open", log)
        self.assertIn("type mismatch", log)
        status, _, log = check_module(ROOT, source.replace(":= h", ":= Classical.choose h"), ["wrong"])
        self.assertNotEqual(status, "accepted")
        self.assertIn("noncomputable", log)
        solver = source.replace("p.HasOptimum i", "p.Solver").replace(":= h", ":= h.choose i")
        status, _, log = check_module(ROOT, solver.replace("wrong", "chooseFromSolver"), ["chooseFromSolver"])
        self.assertEqual(status, "accepted", log)
