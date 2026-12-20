"""A disclosed retest on previously observed public instances."""
from unittest import TestCase

from tests.p7.dispatch_repair import MANIFEST, WINNER, benchmark, select


class DispatchRepair(TestCase):
    def test_recompute_all_priorities_before_retest(self):
        report = benchmark()
        self.assertFalse(report["held_out"])
        self.assertEqual(report["family"], "open")
        self.assertEqual(len(report["trials"]), 32)
        self.assertEqual(len(set(report["decision"]["programs"])), 32)
        self.assertEqual(sum(t["run"]["status"] == "within_bound" for t in report["trials"]), 19)
        self.assertEqual(report["decision"]["selected"], WINNER.id)
        self.assertEqual(report["coefficients"], [128, 2])
        self.assertEqual(report["decision"]["training"], "dmu41")
        self.assertEqual(report["decision"]["budget"], MANIFEST["fuel"])
        self.assertEqual({k:v["makespan"] for k,v in report["retest"].items()},
                         dict(ta01=1440, ta41=2515, ta71=6999, dmu41=4109, dmu61=7248, dmu76=9455))
        for record in report["retest"].values():
            self.assertEqual(record["status"], "within_bound")
            self.assertEqual(record["program"], WINNER.id)
            self.assertEqual(record["fuel"], 2000000)
            self.assertEqual(record["interpreter_exit"]["reason"], "enumeration_limit")
        self.assertEqual(report["retest"]["dmu41"]["trace"], select(report["trials"])["run"]["trace"])

    def test_incomplete_or_out_of_contract_is_never_selected(self):
        self.assertIsNone(select([dict(run=dict(status="incomplete")), dict(run=dict(status="miss"))]))
