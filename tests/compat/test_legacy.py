"""Exercise the frozen CLI in a separate process, without importing it into core."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import unittest

LEGACY = Path(__file__).resolve().parents[2] / "legacy"
CASES = Path(__file__).with_name("v04.json")


def stable(value):
    if isinstance(value, list):
        return [stable(item) for item in value]
    if isinstance(value, dict):
        return {k: stable(v) for k, v in value.items() if k not in {"elapsed_ms", "wall_time_ms"}}
    return value


def run_case(args):
    result = subprocess.run([sys.executable, "-B", "orproof.py", *args], cwd=LEGACY,
                            capture_output=True, encoding="utf-8", timeout=30,
                            env={**os.environ, "PYTHONIOENCODING": "utf-8"})
    output = stable(json.loads(result.stdout))
    match = re.search(r"\b(E_[A-Z0-9_]+)\b", output.get("error", ""))
    return dict(exit_code=result.returncode, error_code=match.group(1) if match else None,
                output=output)


class LegacyInterface(unittest.TestCase):
    def test_fixtures(self):
        cases = json.loads(CASES.read_text(encoding="utf-8"))
        self.assertTrue(any(c["expected"]["error_code"] for c in cases))
        self.assertTrue(any(c["expected"]["exit_code"] == 0 for c in cases))
        for case in cases:
            with self.subTest(args=case["args"]):
                self.assertEqual(run_case(case["args"]), case["expected"])
