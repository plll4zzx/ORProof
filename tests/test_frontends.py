import json
from pathlib import Path
import subprocess
import sys
import unittest

from core.math import Diagnostic
from frontends import bind
from frontends.legacy_v04 import bind as adapt

ROOT = Path(__file__).resolve().parents[1]


class FrontendTests(unittest.TestCase):
    def test_explicit_dialect(self):
        with self.assertRaisesRegex(Diagnostic, "E_DIALECT"):
            bind(ROOT / "examples/knapsack.json", {}, "auto")

    def test_reject_outside_fragment(self):
        with self.assertRaisesRegex(Diagnostic, "E_LEGACY_UNSUPPORTED"):
            bind(ROOT / "legacy/models/tsp.orp", {}, "legacy.v04")
        for expr in ("abs(x)", "sum(i for i in range(2) if i)", "x.__class__", "2.5"):
            with self.subTest(expr=expr), self.assertRaisesRegex(Diagnostic, "E_LEGACY_UNSUPPORTED"):
                adapt("var x in 0..1\nminimize " + expr, {})

    def test_frozen_constants(self):
        with self.assertRaisesRegex(Diagnostic, "E_OVERRIDE"):
            bind(ROOT / "legacy/models/knapsack.orp", {"n": 0}, "legacy.v04")

    def test_evaluate_cli(self):
        def invoke(*args):
            proc = subprocess.run([sys.executable, "-B", "-m", "frontends", *args],
                                  cwd=ROOT, capture_output=True, text=True, timeout=15)
            return proc.returncode, json.loads(proc.stdout)
        args = ("--dialect", "orproof.problem.v1", "--point", "examples/pack.point.json")
        status, report = invoke("examples/knapsack.json", "--data", "examples/items.json", *args)
        self.assertEqual(status, 0)
        self.assertEqual(report["status"], "evaluated")
        self.assertEqual(report["direction"], "maximize")
        self.assertEqual(report["objective"], 15)
        status, report = invoke("examples/knapsack.json", *args)
        self.assertEqual(status, 1)
        self.assertEqual(report["diagnostic"]["code"], "E_MISSING")
