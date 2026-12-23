"""Release smoke tests. Use an independent enumeration for the finite grid."""
import json
import subprocess
import sys
from unittest import TestCase

from frontends import demo


class DemoTests(TestCase):
    def test_without_site_packages(self):
        proc = subprocess.run([sys.executable, "-B", "-S", "-m", "frontends.demo", "--json"],
                              cwd=demo.ROOT, capture_output=True, text=True, check=True)
        report = json.loads(proc.stdout)
        self.assertEqual(report["cases"], 205)
        self.assertIsNone(report["baseline"])
        self.assertEqual(report["acceptance"], "open")
        rows = report["programs"]
        self.assertEqual([r["program"] for r in rows], ["batch", "residual", "withhold"])
        self.assertEqual([r["steps"] for r in rows], [3500, 4925, 4925])
        self.assertEqual([len(r["counterexamples"]) for r in rows], [0, 0, 41])
        for row in rows:
            self.assertEqual(row["sample"]["x"], 2)
            self.assertEqual(row["sample"]["status"], "execution_checked")
            self.assertEqual(row["typed_family"], "not_run")
        failures = rows[-1]["counterexamples"]
        self.assertEqual(len({(r["n"], r["q"]) for r in failures}), len(failures))
        for row in failures:
            n, q = row["n"], row["q"]
            self.assertIn(n, range(41))
            self.assertIn(q, range(5))
            capacity = next(k for k in range(0, n + 3, 3) if k >= n)
            feasible = [x for x in range(3) if x <= q and x + n <= capacity]
            self.assertIn(row["x"], feasible)
            self.assertLess(row["x"], max(feasible))

    def test_wrong_source_pin_fails_without_claiming_success(self):
        proc = subprocess.run([sys.executable, "-B", "-m", "frontends.demo", "--prove", "0"*64, "--json"],
                              cwd=demo.ROOT, capture_output=True, text=True)
        self.assertEqual(proc.returncode, 1)
        self.assertIn("E_EVIDENCE", proc.stderr)
        self.assertFalse(proc.stdout)
