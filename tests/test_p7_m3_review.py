"""The review records observations only, including incomplete and stale evidence."""
from copy import deepcopy
from unittest import TestCase

from checks import m1
from core.math import identity
from tests.p7 import m3_review as review
from tests.p7.unweighted import PIN, ROOT


class Review(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = review.prepare(PIN)

    def test_roster_and_boundaries(self):
        self.assertEqual(len(self.plan["layers"]), 9)
        self.assertEqual(len(self.plan["requirements"]), 52)
        self.assertEqual(len(self.plan["steps"]), 10)
        self.assertEqual(len(self.plan["safety"]), 35)
        self.assertFalse(any("guarded_linux" in n for n in self.plan["tests"]))
        self.assertEqual(self.plan["safety"]["S17"]["review"], "paused")
        self.assertEqual({k for k,r in self.plan["safety"].items() if r["first"] == "M3"},
                         {"S14", "S22", "S23", "S31", "S33"})
        for item in self.plan["layers"].values():
            self.assertIsNone(item["score"])
            self.assertEqual(len(set(item["tests"])), 2)
        with self.assertRaises(ValueError):
            review.prepare("0"*64)

    def test_missing_outcomes_and_old_version(self):
        failed = dict(schema=m1.RUN, version=self.plan["version"], suite="portable", status="failed",
                      runtime=dict(system="fixture", machine="fixture", python="fixture"),
                      acceptance="open", incidents=[], ran=0, tests=dict.fromkeys(self.plan["tests"], "not_run"))
        report = review.combine(self.plan, failed, None)
        self.assertEqual(report["acceptance"], "open")
        self.assertIn("scenario_failures", report["blockers"])
        self.assertIn("full_regression", report["blockers"])
        for change in (dict(status="observed"), dict(version={}), dict(tests={})):
            with self.assertRaises(ValueError):
                review.combine(self.plan, dict(failed, **change), None)
        changed = deepcopy(self.plan)
        changed["version"]["docs"] = "0"*64
        with self.assertRaises(ValueError):
            review.combine(changed, failed, None)

    def test_missing_or_relabelled_observations(self):
        from unittest.mock import patch
        from tempfile import TemporaryDirectory
        from pathlib import Path

        with self.assertRaisesRegex(ValueError, "two complete"):
            review.matrices([], [])
        with TemporaryDirectory() as folder:
            paths, receipts = [], []
            for i in range(2):
                report = dict(label=i, observations=[dict(elapsed_ns=123)])
                path = Path(folder)/str(i)
                path.write_text(review.json.dumps(report))
                paths.append(path)
                receipts.append(identity(review.research_matrix.SCHEMA, report))
            evidence = dict(summary=dict(reformulation=[dict(agreement=True)]))
            with patch.object(review.research_matrix, "read_prior", return_value=evidence), \
                 patch.object(review.matrix_results, "rows", return_value=[dict(status="open")]), \
                 self.assertRaisesRegex(ValueError, "distinct observations"):
                review.matrices(paths, receipts)

    def test_old_matrix_is_not_current(self):
        path = ROOT/"tests/p7/receipts/m3-matrix.json"
        receipt = identity(review.research_matrix.SCHEMA, review.json.loads(path.read_bytes()))
        with self.assertRaisesRegex(ValueError, "changed plan"):
            review.matrices([path, path], [receipt, receipt])
