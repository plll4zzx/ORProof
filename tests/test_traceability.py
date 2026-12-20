"""The ledger is an evidence index, not an attestation that a requirement passed."""
from copy import deepcopy
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from checks.regression import compare_report, run_modules, validate_suite
from checks.trace import ROOT, LEDGER, LOCK, IDS, EARLIER, Invalid, audit, design, fingerprints, table


class ModuleRegression(TestCase):
    def setUp(self):
        self.report = dict(suites={}, errors=[], status="running")
        self.inventory = {"tests.one": ["tests.one.A.x"], "tests.two": ["tests.two.B.y"]}
        self.rows = [dict(ran=1, passed=list(group), skipped=[], errors=[], unexpected=[],
                          expected_failures=[]) for group in self.inventory.values()]

    def collect(self, output=None):
        return run_modules(self.report, output, "tests", "test*.py")

    def test_real_discovery_and_isolated_execution_match(self):
        code, row = run_modules(self.report, None, "tests", "test_math.py")
        self.assertEqual(code, 0)
        self.assertEqual(self.report["errors"], [])
        self.assertEqual(row["passed"], self.report["discovered"]["tests.test_math"])
        self.assertNotIn("running_module", self.report)

    def test_module_cannot_report_missing_extra_duplicate_or_skipped_cases(self):
        for change in (dict(passed=[]), dict(passed=["tests.two.B.y"]),
                       dict(passed=["tests.one.A.x"]*2), dict(skipped=[["tests.one.A.x","skip"]]),
                       dict(passed=["tests.one.A.x","extra"],ran=2)):
            self.report["errors"].clear()
            calls = [(0,self.inventory), (0,dict(self.rows[0], **change)), (0,self.rows[1])]
            with self.subTest(change=change), patch("checks.regression.invoke", side_effect=calls):
                self.collect()
                self.assertTrue(self.report["errors"])

    def test_archived_f0_replays_differ_only_in_reviewed_sources(self):
        from hashlib import sha256
        changes = {
            "kernel.py": ("8e20208c9e779b2a6672eb25efa6f47b4e9bf8e58bfcd4e194533340a70bc5f9",
                          "e2a1cf9d1f144523d8dbc44dc758114da12b80bacf8417664fb5ede7f2c340e3"),
            "f0.py": ("abda30dca4538977cbd7aa0298f534e3b9449ba39a3a67b8640603f725f22980",
                      "4094732e0ca9d09e561be465db7728113c3e3c11ad848feaa956f94c8dd9245e"),
        }
        for name in ("prefix.json", "broken.json"):
            prior = json.loads((ROOT/"legacy/f0/5d2ff44"/name).read_bytes())
            current = json.loads((ROOT/"formal/reports"/name).read_bytes())
            for file, (before, after) in changes.items():
                self.assertEqual(prior["sources"][file], before)
                actual = (ROOT/"formal"/file).read_text(encoding="utf8")
                self.assertEqual(sha256(actual.encode()).hexdigest(), after)
                prior["sources"][file] = after
            self.assertEqual(current, prior)
            self.assertEqual(compare_report(current, prior), [])

    def test_module_inventory_is_mandatory_and_distinct(self):
        for inventory in ({}, {"tests.a":[]}, {"tests.a":["tests.b.X.y"]},
                          {"tests.a":["tests.a.X.y"]*2}):
            with self.subTest(inventory=inventory), patch("checks.regression.invoke", return_value=(0,inventory)):
                with self.assertRaises(ValueError):
                    self.collect()

    def test_timeout_retains_completed_cases_without_issuing_success(self):
        calls = [(0,self.inventory), (0,self.rows[0]), subprocess.TimeoutExpired("tests.two",1800)]
        with TemporaryDirectory() as root, patch("checks.regression.invoke", side_effect=calls):
            output = Path(root)/"checkpoint.json"
            with self.assertRaises(subprocess.TimeoutExpired):
                self.collect(output)
            record = json.loads(output.read_bytes())
            self.assertEqual(record["status"], "running")
            self.assertEqual(record["running_module"], "tests.two")
            self.assertEqual(record["suites"]["main"]["passed"], ["tests.one.A.x"])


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
