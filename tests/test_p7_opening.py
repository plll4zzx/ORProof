"""Fixed-fee transfer checks. Never accept arithmetic from a saved Lean receipt."""
from copy import deepcopy
from unittest import TestCase
from unittest.mock import patch

from formal import kernel
from tests.p7.evidence import Mismatch
from tests.p7.opening import check, generate, parse, study

DATA = b"2 1  5 5  5 7  1 1 2"


class Opening(TestCase):
    def test_opening_recovery_all_modes_and_cut(self):
        report = study(DATA, 3)
        result = check(DATA, report, synthetic_budget=3)
        self.assertEqual(result["opening_projection"], "accepted")
        self.assertEqual(result["global_bound"], "python_replay")
        self.assertEqual(result["cuts_checked_by_python"], [3])
        self.assertEqual([r["index"] for r in result["nodes"]], [0, 1, 2, 4])
        self.assertIn("Opening.transfer", result["axioms"])
        self.assertNotIn("Projection.node3", result["axioms"])
        with patch("tests.p7.facility.solve", side_effect=AssertionError("unexpected search")):
            self.assertEqual(check(DATA, report, synthetic_budget=3, receipt=result), result)
        forged = deepcopy(result)
        forged["global_bound"] = "lean"
        with self.assertRaisesRegex(Mismatch, "/receipt/global_bound"):
            check(DATA, report, synthetic_budget=3, receipt=forged)

    def test_lean_rejects_false_fee_rate_decision_or_bound(self):
        source, names, *_ = generate(parse(DATA), study(DATA, 3))
        kernel.build(kernel.ROOT)
        for before,after in [
            (".free, 5, 25, 5, 1", ".free, 5, 25, 4, 1"),
            ("[true, false] 5 10 30", "[false, false] 5 10 30"),
            ("[true, false] 5 10 30", "[true, false] 5 11 30"),
            ("[true, false] 5 30 30", "[true, false] 5 30 5"),
        ]:
            with self.subTest(edit=after):
                self.assertEqual(source.count(before), 1)
                status, _, log = kernel.check_module(kernel.ROOT, source.replace(before,after), names)
                self.assertNotEqual(status, "accepted")
                self.assertIn("rfl", log)

    def test_scale_and_infeasibility_stay_separate(self):
        raw = b"2 1 3 4.5 5 6.7 1 1 0"
        result = check(raw, study(raw, 3), synthetic_budget=3)
        self.assertEqual([r["unit"] for r in result["nodes"]], [50, 10, 10, 10])
        raw = b"1 1 1 1 2 0"
        result = check(raw, study(raw, 3), synthetic_budget=3)
        self.assertEqual(result["cuts_checked_by_python"], [0])
        self.assertFalse(result["nodes"])
        self.assertFalse(any(name.startswith("Projection.") for name in result["axioms"]))

    def test_changed_report_rejected_before_lean(self):
        report = study(DATA, 3)
        report["nodes"][1]["offset"] = 10
        with patch("tests.p7.opening.kernel.build", side_effect=AssertionError("premature Lean call")):
            with self.assertRaisesRegex(Mismatch, "/offset"):
                check(DATA, report, synthetic_budget=3)
            with self.assertRaisesRegex(Mismatch, "/report"):
                check(DATA, None, synthetic_budget=3)
