"""Conditional coverage is independent of flow optimality and feasible recovery."""
from copy import deepcopy
from unittest import TestCase

from formal import kernel
from tests.p7.branch_cover import certify, encode, generate
from tests.p7.evidence import Mismatch
from tests.p7.facility import study

RAW = b"2 1 5 5 5 7 1 1 2"


class BranchCover(TestCase):
    def test_bounds_conditional_on_leaf_facts_and_cuts(self):
        reports = [study(RAW, 0), study(RAW, 3), study(b"1 1 1 2 3 4", 1)]
        result = certify(reports)
        self.assertEqual(result["conditional_cover"], "accepted")
        self.assertEqual(result["leaf_premises"], "required")
        self.assertEqual(result["scopes"][1]["leaves"], [2,3,4])
        self.assertEqual(result["scopes"][1]["live"], [2,4])
        self.assertIsNone(result["scopes"][2]["lower"])
        self.assertEqual(len(result["axioms"]), 5)

    def test_missing_sibling_and_wrong_frontier_rejected(self):
        report = study(RAW, 3)
        bad = deepcopy(report)
        bad["leaves"].pop()
        with self.assertRaisesRegex(Mismatch, "leaves"):
            encode(bad)
        bad = deepcopy(report)
        bad["nodes"].pop()
        bad["leaves"].pop()
        with self.assertRaisesRegex(Mismatch, "missing branch"):
            encode(bad)
        bad = deepcopy(report)
        bad["nodes"].append(bad["nodes"][0])
        with self.assertRaisesRegex(Mismatch, "duplicate"):
            encode(bad)

    def test_lean_rejects_swapped_branch_or_false_aggregate(self):
        source, names, *_ = generate([study(RAW, 3)])
        kernel.build(kernel.ROOT)
        for before, after in [
            ("(1, true), (0, false)", "(1, false), (0, false)"),
            ("Tree.Claim tree0 (some 6)", "Tree.Claim tree0 (some 7)"),
            ("Tree.Claim tree0 (some 6)", "Tree.Claim tree0 none"),
        ]:
            with self.subTest(edit=after):
                self.assertEqual(source.count(before), 1)
                status, _, log = kernel.check_module(kernel.ROOT, source.replace(before, after), names)
                self.assertNotEqual(status, "accepted")
                self.assertIn("rfl", log)
