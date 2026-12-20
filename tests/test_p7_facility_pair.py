"""Paired branching protocol regression and rejection of cherry-picking."""
from copy import deepcopy
from unittest import TestCase
from unittest.mock import patch

from core.math import load
from tests.p7.evidence import Mismatch
from tests.p7.facility import FOLDER, study
from tests.p7.facility_pair import DATA, PROTOCOL, paired, stamp

RAW = b"2 2  5 5  5 10  1 0 100 1 100 0"
CASES = {"a":RAW, "b":b"2 1 1 1 1 1 3 0 0"}


class BranchComparison(TestCase):
    def setUp(self):
        self.spec = dict(load(FOLDER/"comparison.json"), inputs=list(CASES), max_splits=1)
        self.report = paired(self.spec, CASES)

    def test_inputs_and_budget_were_pinned(self):
        self.assertEqual(stamp(FOLDER/"comparison.json"), PROTOCOL)
        self.assertEqual(stamp(FOLDER/"inputs.json"), DATA)
        protocol, files = load(FOLDER/"comparison.json"), load(FOLDER/"inputs.json")
        self.assertEqual(protocol["inputs"], [f"cap{k}1" for k in range(5,14)])
        self.assertEqual(set(files), set(protocol["inputs"]))
        self.assertEqual(len(set(files.values())), 9)
        self.assertEqual(protocol["max_splits"], 15)

    def test_same_bound_different_split_no_search_in_replay(self):
        trials = self.report["trials"]
        a, b = [trials[key]["a"]["nodes"][0] for key in self.spec["rules"]]
        self.assertEqual(a["lower"], b["lower"])
        self.assertEqual((a["split"], b["split"]), (0,1))
        self.assertEqual(self.report["summary"]["leaders"], ["index", "max_loss"])
        self.assertEqual(self.report["summary"]["optimal"], {"index":0,"max_loss":0})
        self.assertIsNone(self.report["summary"]["gaps"]["b"]["index"])
        with patch("tests.p7.facility.solve", side_effect=AssertionError("no search")):
            self.assertEqual(paired(self.spec, CASES, self.report), self.report)

    def test_no_omissions_rule_exchange_or_forged_winner(self):
        with patch("tests.p7.facility.solve", side_effect=AssertionError("no search")):
            bad = deepcopy(self.report)
            del bad["trials"]["index"]["b"]
            with self.assertRaisesRegex(Mismatch, "/trials/index"):
                paired(self.spec, CASES, bad)
            bad = deepcopy(self.report)
            bad["trials"]["index"]["a"] = None
            with self.assertRaisesRegex(Mismatch, "/trials/index/a"):
                paired(self.spec, CASES, bad)
            bad = deepcopy(self.report)
            bad["trials"]["index"] = bad["trials"]["max_loss"]
            with self.assertRaisesRegex(Mismatch, "branch_rule"):
                paired(self.spec, CASES, bad)
            bad = deepcopy(self.report)
            bad["summary"]["leaders"] = ["max_loss"]
            with self.assertRaisesRegex(Mismatch, "leaders"):
                paired(self.spec, CASES, bad)
            bad = deepcopy(self.report)
            bad["observed_ns"]["index"]["b"] = -1
            with self.assertRaisesRegex(Mismatch, "observed_ns"):
                paired(self.spec, CASES, bad)
            with self.assertRaisesRegex(Mismatch, "/protocol"):
                paired(dict(self.spec,max_splits=2), CASES, self.report)

    def test_legacy_reports_distinct_from_explicit_rules(self):
        with self.assertRaisesRegex(Mismatch, "scope"):
            study(RAW, 1, study(RAW, 1), rule="max_loss")
        with self.assertRaisesRegex(Mismatch, "rule"):
            study(RAW, 1, rule="invalid")
        tie = RAW.replace(b"5 10 ", b"5 5 ")
        for rule in self.spec["rules"]:
            self.assertEqual(study(tie, 1, rule=rule)["nodes"][0]["split"], 0)
