"""The ledger is an evidence index, not an attestation that a requirement passed."""
from copy import deepcopy
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
from unittest import TestCase

from checks.regression import compare_report, validate_suite
from checks.trace import ROOT, LEDGER, LOCK, IDS, EARLIER, Invalid, audit, design, fingerprints, table


class Traceability(TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        for name in ("docs/requirements.md", "docs/detailed-design.md",
                     "docs/implementation-plan.md", LOCK, LEDGER):
            target = self.root/name
            target.parent.mkdir(exist_ok=True)
            shutil.copyfile(ROOT/name, target)

    def change(self, path, old, new):
        file = self.root/path
        text = file.read_text(encoding="utf8")
        self.assertIn(old, text)
        file.write_text(text.replace(old, new, 1), encoding="utf8")

    def test_whole_ledger_has_known_evidence_boundaries(self):
        report = audit()
        self.assertEqual(tuple(report["items"]), IDS)
        self.assertEqual(report["mapped"] + len(report["absent"]), 52)
        self.assertIn("test_abstract_violation_cannot_reject", str(report["items"]["R14"]["tests"]))
        self.assertIn("Indexed.permutation", [Path(d["file"]).stem+"."+d["declaration"]
                                              for d in report["items"]["R13"]["lean"]])
        self.assertNotIn("passed", report)
        self.assertEqual(set(fingerprints(design(ROOT))), set(IDS)-set(report["absent"]))

    def test_previous_baseline_is_visible_and_strict_mode_rejects_it(self):
        for file in (self.root/"docs").glob("*.md"):
            if file.name == "development-status.md":
                continue
            lines = file.read_text(encoding="utf8").splitlines()
            lines = [s for s in lines if not any(s.startswith("| "+key) for key in set(IDS)-EARLIER)]
            file.write_text("\n".join(lines), encoding="utf8")
        self.assertEqual(set(design(self.root)), EARLIER)
        with self.assertRaisesRegex(Invalid, "missing requirements"):
            design(self.root, True)

    def test_mapping_and_criterion_drift(self):
        self.change("docs/requirements.md", "| R14 |", "| R14 | 变更")
        with self.assertRaisesRegex(Invalid, "review changed.*R14"):
            audit(self.root)
        self.change("docs/implementation-plan.md", "R12、R13、R14、R15", "R12、R13、R15")
        with self.assertRaisesRegex(Invalid, "different IDs"):
            audit(self.root)

    def test_duplicates_and_unrecognized_requirements(self):
        for key in ("R01", "R46", "Q08"):
            with self.subTest(key=key), self.assertRaises(Invalid):
                table("| R01 | a | b |\n| "+key+" | x | y |", "sample", 3)

    def test_missing_method_and_declaration(self):
        from checks.trace import references
        for link, kind in (("[no_test](../tests/test_math.py)", "test"),
                           ("[missing](../formal/ORProof/Loop.lean)", "lean"),
                           ("[outside](../../settings.py)", "implementation")):
            with self.subTest(link=link), self.assertRaises(Invalid):
                references(ROOT, "R01", link, kind)

    def test_skips_lost_methods_and_forged_reports_fail(self):
        result = dict(ran=2, passed=["a", "b"], skipped=[], errors=[], expected_failures=[], unexpected=[])
        self.assertFalse(validate_suite(result, 2, ["a"]))
        self.assertTrue(validate_suite(result, 2, ["c"]))
        self.assertTrue(validate_suite(result, 3))
        for patch in (dict(skipped=["a"]), dict(passed=["a", "a"]), dict(errors=["b"])):
            self.assertTrue(validate_suite(dict(result, **patch), 2))
        expected = dict(status="open", payload=dict(cost=1))
        actual = deepcopy(expected)
        actual["payload"]["cost"] = True
        self.assertEqual(compare_report(actual, expected), ["payload"])
        self.assertEqual(compare_report(dict(expected, extra=None), expected), ["extra"])
        self.assertEqual(compare_report(expected, expected), [])
