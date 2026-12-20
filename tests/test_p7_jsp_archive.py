"""Test links from the frozen public selection through each paired result."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic
from core.synthesis.rounds import Round
from tests.p7.evidence import Mismatch, read_report
from tests.p7.jsp_audit import check_round
from tests.p7.jsp_holdout import RECEIPTS, paired


class PublicArchive(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = read_report(RECEIPTS/"jsp-holdout.json")[0]

    def test_archived_round_preserves_timeouts_and_pairing(self):
        host, decision, programs = check_round(self.report)
        evidence = self.report["evaluation"]
        self.assertEqual(evidence["freeze"], decision["id"])
        self.assertEqual(evidence["program_family"], "open")
        self.assertFalse(evidence["blind"])
        self.assertEqual(evidence["events"], ["selection_verified", "holdout_opened", "evaluation_closed"])
        cases = host.inputs(evidence["inputs"])
        runs = evidence["runs"]
        self.assertEqual(set(runs), set(programs))
        for k, rows in runs.items():
            self.assertEqual(set(rows), {name for name, _, _ in cases})
            for name, row in rows.items():
                self.assertEqual(row["program"], programs[k].id)
                self.assertEqual(row["fuel"], 2000000)
                if name == "ta72" and k in ("cyclic", "earliest"):
                    self.assertEqual(row["diagnostic"]["code"], "E_FUEL")
                else:
                    self.assertEqual(row["status"] == "within_bound", row["makespan"] <= 2*row["lower"])
        for key, expected in evidence["comparisons"].items():
            control, contender = key.split("->")
            self.assertEqual(paired(runs[control], runs[contender]), expected)
        fixed = evidence["comparisons"]["budgeted->template"]
        self.assertEqual([fixed[k] for k in ("improved", "equal", "degraded", "maximum_degradation",
                                             "sum_delta", "sum_reads")], [4, 1, 1, 2, -545, 78635])
        self.assertEqual(evidence["comparisons"]["budgeted->open"]["result"], "worse")

    def test_relabelled_decision_or_forged_success_is_rejected(self):
        for section, key, value in (("freeze", "selection", "new"),
                                    ("evaluation", "blind", True),
                                    ("evaluation", "program_family", "proved")):
            bad = deepcopy(self.report)
            bad[section][key] = value
            with self.assertRaises(Mismatch):
                check_round(bad)
        bad = deepcopy(self.report)
        bad["evaluation"]["runs"]["earliest"]["ta72"]["status"] = "within_bound"
        with self.assertRaises(Mismatch):
            check_round(bad)

    def test_spent_round_does_not_open_cases_again(self):
        host, _, _ = check_round(self.report)
        with TemporaryDirectory() as d:
            study = Round(Path(d)/"round.sqlite", "jsp-public-v1", host)
            with patch.object(host, "_evaluate", side_effect=InterruptedError):
                with self.assertRaises(InterruptedError):
                    study.start(lambda: self.report["evaluation"]["inputs"])
            with self.assertRaisesRegex(Diagnostic, "E_ROUND"):
                study.start(lambda: self.fail("repeated start opened held-out cases"))
            with self.assertRaisesRegex(Diagnostic, "E_ROUND"):
                study.evaluate(lambda: self.fail("interrupted round opened cases again"))
