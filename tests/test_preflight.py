"""Break the P7 inventory and work-package index before trusting either check."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from checks import freeze, packages
from checks.trace import ROOT, Invalid
from tests.cover_oracle import calibrate


class Inventory(TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        for path in freeze.REQUIRED:
            self.add(path, b"test\n")
        self.add("library/old.json", b"{}")
        self.lock = self.root/freeze.LOCK
        self.initial = freeze.snapshot(self.root)
        self.lock.write_text(json.dumps(self.initial))

    def add(self, key, content=b"new"):
        path = self.root/key
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_bytes(content)

    def test_changed_removed_and_untracked_files(self):
        self.add("core/program/lower.py")
        self.add("formal/kernel.py")
        self.add("library/methods.json")
        (self.root/"core/program/runtime.py").unlink()
        for path in ("library/p7/domain.py", "core/backends/shortcut.py", "frontends/solver.pyd",
                     "formal/ORProof/Unreviewed.lean", "outside.py", "docs/dispatch.py"):
            self.add(path)
        report = freeze.verify(self.root)
        self.assertEqual(report["status"], "drift")
        self.assertEqual(len(report["changed"]), 3)
        self.assertEqual(report["deleted"], ["core/program/runtime.py"])
        self.assertEqual(len(report["prohibited"]), 6)
        self.assertFalse(report["additions"])

    def test_extension_files_are_listed_without_certifying_them(self):
        for path in ("examples/p7/task.json", "examples/p7/a.orp", "library/p7/a.lean",
                     "library/p7/model.json", "tests/test_p7_run.py"):
            self.add(path)
        self.add("docs/notes.md")
        self.add("formal/kernel.py", b"test\r\n")
        report = freeze.verify(self.root, expect=self.initial["id"])
        self.assertEqual(report["status"], "unchanged")
        self.assertEqual(report["extension_acceptance"], "open")
        self.assertEqual(report["additions"]["library/p7/a.lean"]["kind"], "proof_source")
        self.assertEqual(len(report["additions"]), 5)
        self.assertIn("docs/notes.md", report["documentation"])
        self.add("library/old.json")
        self.assertIn("library/old.json", freeze.verify(self.root)["changed"])

    def test_independent_pin_detects_rebaselining(self):
        self.add("formal/kernel.py")
        revised = freeze.snapshot(self.root)
        self.lock.write_text(json.dumps(revised))
        with self.assertRaisesRegex(ValueError, "baseline"):
            freeze.verify(self.root, expect=self.initial["id"])
        revised["files"].pop("formal/kernel.py")
        self.lock.write_text(json.dumps(revised))
        with self.assertRaisesRegex(ValueError, "baseline"):
            freeze.verify(self.root)

    def test_no_hidden_executable_in_an_extension(self):
        self.add("examples/p7/entry.json.py")
        self.add("library/p7/__pycache__/adapter.py")
        self.add("tests/test_p7.py")
        self.add("core/.tools/hook.py")
        self.assertEqual(len(freeze.verify(self.root)["prohibited"]), 4)


class Preflight(TestCase):
    def setUp(self):
        self.plan = (ROOT/"docs/implementation-plan.md").read_text(encoding="utf8")
        self.registry = json.loads((ROOT/"checks/packages.json").read_bytes())
        self.current = "| P6-04 |" in self.plan

    def test_changed_or_missing_criterion_is_rejected(self):
        row = next(line for line in self.plan.splitlines() if line.startswith("| P2-02 |"))
        for change in ("", row+" changed", row+"\n"+row):
            with self.assertRaises(Invalid):
                packages.review(self.plan.replace(row, change), self.registry, [], current=self.current)

    def test_names_must_have_passed_and_older_baseline_stays_visible(self):
        old = "\n".join(line for line in self.plan.splitlines()
                        if not any(line.startswith("| "+key+" |") for key in packages.SUPPLEMENT))
        with self.assertRaises(Invalid):
            packages.review(old, self.registry, [])
        result = packages.review(old, self.registry, [], current=False)
        self.assertEqual(set(result["absent"]), packages.SUPPLEMENT)
        self.assertEqual(len(result["evidence"]), 32)
        self.assertIn(self.registry["P2-02"]["tests"][0], result["missing"])
        self.assertEqual(result["stage_acceptance"], "open")

    def test_cover_calibration(self):
        report = calibrate()
        self.assertEqual(report["unweighted"], dict(graphs=1100, paths=8531, strategy_sensitive=400))
        self.assertEqual(report["weighted"], dict(instances=5422, paths=22486, grid=183988))
        self.assertEqual(report["family"], "open")
