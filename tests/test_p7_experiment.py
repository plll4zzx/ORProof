"""Exercise the public alpha commands without any installed packages."""
import csv
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest import TestCase
from xml.etree import ElementTree

from checks.freeze import ROOT
from tests.p7.assembly_figure import figure


class FirstRun(TestCase):
    def cli(self, *args, module="frontends.experiment", code=0):
        result = subprocess.run([sys.executable, "-B", "-S", "-m", module, *args], cwd=ROOT,
                                capture_output=True, encoding="utf8", timeout=90)
        self.assertEqual(result.returncode, code, result.stderr)
        return result.stdout if code == 0 else result.stderr

    def test_walkthrough_and_sample(self):
        output = self.cli("--case", "1", "1")
        self.assertIn("E_INVARIANT", output)
        self.assertIn(output, (ROOT/"docs/guides/quickstart.md").read_text(encoding="utf8"))
        sample = json.loads(self.cli("--case", "13", "5", "--json"))
        self.assertEqual(sample["typed_family"], "not_run")
        self.assertEqual({r["program"]:r["value"] for r in sample["cases"]},
                         dict(match=23, doubling=23, direct=23, limited=19, serial=23))
        self.assertTrue(all(r["optimum"] == 23 for r in sample["cases"]))
        self.assertEqual(sample["results"]["limited"]["optimal"], 0)

    def test_invalid_inputs_and_existing_output(self):
        for pair in [("-1","0"), ("0","18")]:
            self.assertIn("between 0 and 17", self.cli("--case", *pair, code=2))
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"existing.csv"
            path.write_bytes(b"keep")
            self.assertIn("already exists", self.cli("--case", "1", "1", "--csv", path, code=2))
            self.assertEqual(path.read_bytes(), b"keep")

    def test_grid_matches_csv_reference_figure_and_legacy_summary(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"cases.csv"
            report = json.loads(self.cli("--json", "--csv", path))
            with path.open(encoding="utf8", newline="") as stream:
                exported = list(csv.DictReader(stream))
        rows = report["cases"]
        self.assertEqual(len(rows), 1620)
        self.assertEqual(len({(r["program"], r["a"], r["b"]) for r in rows}), len(rows))
        self.assertEqual(exported, [{k:"" if v is None else str(v) for k, v in r.items()} for r in rows])
        for r in rows:
            kits = min(8, r["a"], r["b"])
            self.assertEqual(r["optimum"], 3*kits+min(8,r["a"]-kits))
        results = report["results"]
        self.assertEqual(results, json.loads(self.cli(module="tests.p7.assembly_experiment")))
        self.assertEqual({name:(s["checked"], s["optimal"], s["invariant_errors"])
                          for name, s in results.items()},
                         dict(match=(324,324,0), doubling=(324,324,0), direct=(324,324,0),
                              limited=(324,198,0), serial=(143,143,181)))
        svg = figure(rows)
        self.assertEqual(svg, (ROOT/"docs/guides/images/assembly-grid.svg").read_text(encoding="utf8"))
        self.assertEqual(len(ElementTree.fromstring(svg).findall(".//{*}rect/{*}title")), 648)
        readme = (ROOT/"README.md").read_text(encoding="utf8")
        for name, result in results.items():
            row, = [s for s in readme.splitlines() if s.startswith(f"| [{name}]")]
            self.assertIn(f"| {result['checked']} | {result['optimal']} |", row)

    def test_plain_text_grid_explains_the_negative_control(self):
        output = self.cli()
        self.assertIn("--case 1 1", output)
        self.assertIn("126 inputs", output)
        self.assertIn("No Lean proofs were run", output)
