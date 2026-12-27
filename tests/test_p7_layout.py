"""Engineering changes preserve mathematical sources and historical identities."""
import json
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
        self.assertEqual(scan["roles"]["tests/p7/u11.py"], "compatibility")
        members = set().union(*scan["topics"].values())
        indexed = {name for name in scan["roles"] if name.startswith(("library/p7/", "examples/p7/"))}
        self.assertFalse(indexed - members)
        self.assertTrue(all(scan["topics"].values()))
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
            public = {name for name in row["delta"] if name.startswith("orproof/")}
            allowed = {
                "split-search": {"packed_split", "split_search"},
                "half-search": {"half_frame", "packing_search", "rounding_search", "frame"},
                "rounding": {"rounding"},
                "binary-bounds": {"packing_proposal"},
                "stream-assembly": {"frame"},
                "stream-windows": {"frame"},
                "stream-scan": {"frame"},
                "frame-spans": {"frame"},
                "signed-frame": {"blocks","frame","packed"},
                "packed-projection": {"blocks","packed"},
                "sparse-stages": {"blocks"},
                "block-proof": {"blocks","branch_bytes","branch_search"},
                "sparse-bytes": {"mps_optimal","packing","packing_proposal","sparse_bytes"},
                "recursive": {"construction","modules","driver"},
                "fold-agreement": {"construction","feedback","driver"},
                "scalar-call": {"family"},
                "update-plan": {"construction","driver","feedback"},
                "universal-domain": {"construction"},
                "conjunction": {"construction"},
                "abstraction": {"construction"},
                "cohort": {"__main__","cohort"},
                "screening": {"cohort"},
                "update-sites": {"feedback"},
                "action-trace": {"diagnosis","objects"},
                "portable-execution": {"driver","integer"},
                "selection": {"construction"},
                "solver-fold": {"construction", "driver", "solve_fold"},
                "object-branches": {"construction"},
                "objects": {"__main__", "construction", "driver", "objects"},
                "r8": {"__main__", "containers", "cost", "driver", "integer", "transfer"},
                "construction": {"__main__", "composition", "construction", "driver", "feedback"},
                "revisions": {"composition", "construction", "diagnosis", "driver", "family", "feedback", "language", "modules", "research"},
                "isolation": {"__main__", "cut_modules", "driver", "math_modules", "research", "revisions"},
                "math": {"__main__", "composition", "cost", "cut_modules", "driver", "family", "math_modules"},
                "actions": {"composition", "cut_modules", "diagnosis", "driver", "family", "feedback", "language", "math_modules", "modules"},
                "cuts": {"composition", "diagnosis"},
                "g1012": {"composition", "cut_modules", "diagnosis", "driver", "family", "feedback"},
                "g789": {"__main__", "research", "family"},
                "g456": {"__main__", "sparse"},
                "g123": {"__main__", "composition", "driver", "family", "feedback", "language", "modules"},
            }
            self.assertEqual(public, {f"orproof/{n}.py" for n in allowed.get(key,set())})
            proofs = {name for name in row["delta"] if name.startswith("library/")}
            self.assertEqual(proofs, {"library/p7/ScalarSource.lean", "library/p7/ScalarExecution.lean"}
                             if key=="g123" else {"library/p7/SparseDual.lean"} if key=="g456" else set())
            for name in row["delta"]:
                if key == "public-docs" and name == "formal/README.md":
                    self.assertEqual(row["delta"][name], [old["files"][name], None])
                    self.assertNotIn(name, current["files"])
                else:
                    self.assertFalse(name.startswith(("core/", "formal/", "frontends/")))
                if name in proofs:
                    self.assertIsNone(row["delta"][name][0])
                with self.assertRaises(Mismatch):
                    relocation.engineering_inventory({**current["files"], name:"0"*64})

    def test_archive_and_aliases(self):
        from archive.catalog import verify
        from importlib import import_module
        report = verify()
        self.assertGreaterEqual(report["counts"]["baseline"], 172)
        for name, module in report["aliases"].items():
            with self.subTest(name=name):
                self.assertIs(import_module("tests.p7."+name), import_module(module))

    def test_archive_rejects_changed_evidence(self):
        from archive.catalog import verify
        from unittest.mock import patch
        files, docs = freeze.inventory(ROOT)
        name = "tests/p7/receipts/m3-replay.json"
        with patch.object(freeze, "inventory", return_value=(files, docs)):
            files[name] = "0"*64
            with self.assertRaisesRegex(ValueError, "changed archived file"):
                verify()
            files.pop(name)
            with self.assertRaisesRegex(ValueError, "membership changed"):
                verify()

    def test_repository_preflight(self):
        from checks.__main__ import preflight
        report = preflight(relocation.CURRENT)
        self.assertEqual(report["acceptance"], "open")
        self.assertEqual(report["requirements"], len(trace.IDS))
        self.assertEqual(report["layers"], 9)
        with self.assertRaises(ValueError):
            preflight(relocation.ENGINEERING["u1012"]["before"])
