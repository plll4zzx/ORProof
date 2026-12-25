"""Engineering changes preserve mathematical sources and historical identities."""
import json
from pathlib import Path
import unittest

from checks import freeze, layout, regression, trace
from tests.p7 import relocation
from tests.p7.evidence import Mismatch

ROOT = freeze.ROOT


class Layout(unittest.TestCase):
    def test_public_sources(self):
        files = regression.sources(ROOT)
        public = {p.relative_to(ROOT).as_posix() for p in (ROOT/"orproof").rglob("*.py")}
        self.assertTrue(public and public <= files.keys())
        self.assertFalse(regression.check_links(ROOT))
        rows = trace.audit(require_current=True)["items"]
        self.assertIn("orproof/driver.py", rows["R05"]["modules"])
        self.assertIn("orproof/feedback.py", rows["R07"]["modules"])
        self.assertIn("orproof/cost.py", rows["Q04"]["modules"])
        with self.assertRaises(trace.Invalid):
            trace.references(ROOT, "R05", "[trial](../tests/p7/u12.py)", "implementation")

    def test_dependencies(self):
        scan = layout.audit()
        self.assertEqual(scan["roles"]["orproof/driver.py"], "public")
        self.assertEqual(scan["roles"]["tests/p7/receipts/facility.json"], "archive")
        self.assertIn("orproof.cost.observe", scan["imports"]["orproof/driver.py"])
        self.assertLessEqual(set(scan["test_consumers"]), {
            "checks/jsp_platform.py", "checks/library_observations.py", "checks/model_observations.py",
            "checks/retention_drill.py", "checks/retention_probe.py", "checks/worker_probe.py",
        })

    def test_engineering_history(self):
        current = json.loads((ROOT/freeze.LOCK).read_bytes())
        self.assertEqual(freeze.verify(expect=relocation.CURRENT)["status"], "unchanged")
        for key, row in relocation.ENGINEERING.items():
            old = json.loads((ROOT/f"tests/p7/p7-{key}.lock.json").read_bytes())
            self.assertEqual(old["id"], row["before"])
            self.assertEqual(freeze._stamp(old["files"]), old["id"])
            self.assertEqual(relocation.engineering_inventory(current["files"], key), old["files"])
            with self.assertRaises(ValueError):
                freeze.verify(expect=old["id"])
            for name in row["delta"]:
                self.assertFalse(name.startswith(("orproof/", "core/", "formal/", "frontends/", "library/")))
                with self.assertRaises(Mismatch):
                    relocation.engineering_inventory({**current["files"], name:"0"*64})
