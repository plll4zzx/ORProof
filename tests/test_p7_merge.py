"""Bound exchange replays complete attempts in original units and charges the full roster."""
from copy import deepcopy
from fractions import Fraction
from unittest import TestCase
from unittest.mock import patch

from core.math import canonical
from tests.p7.bounds import Fact, combine
from tests.p7.evidence import Mismatch
from tests.p7.facility import parse, study
from tests.p7.facility_merge import TWICE, exchange


class BoundExchange(TestCase):
    def setUp(self):
        self.inst = parse(b"1 1 2 1.25 2 1.5")
        self.point = dict(active=[1], ship=[2])
        self.budget = dict(metric="nodes",limit=3)

    def merge(self, *facts, spec=TWICE, saved=None):
        checks = {str(i): (lambda _, f=f: f) for i,f in enumerate(facts)}
        return combine(self.inst, spec, self.budget, checks, {k:{} for k in checks}, saved=saved)

    def test_two_sources_rational_scale_and_all_attempts_charged(self):
        facts = [Fact(self.inst.id,1,2,point=self.point),
                 Fact(self.inst.id,1,1,lower=Fraction(8,3)),
                 Fact(self.inst.id,1,1)]
        r = self.merge(*facts, spec=dict(reference="absolute", tolerance=canonical(Fraction(1,12))))
        self.assertEqual(r["gap"], canonical(Fraction(1,12)))
        self.assertEqual(r["quality"]["unit"], 12)
        self.assertEqual(r["status"], "within_bound")
        self.assertEqual(r["usage"], dict(work=3,checks=4))
        self.assertEqual(r["providers"],dict(upper="0",lower="1"))
        self.assertEqual(self.merge(*facts, spec=dict(reference="absolute", tolerance=0))["status"],"open")
        r = self.merge(*facts)
        for field, value in (("usage", dict(work=2,checks=2)), ("decision",None),
                             ("providers", dict(upper="1",lower="0")), ("pending", ["fake"])):
            bad = deepcopy(r)
            bad[field] = value
            with self.assertRaisesRegex(Mismatch, "/merge"):
                self.merge(*facts, saved=bad)

    def test_partial_or_incompatible_facts_do_not_close_goal(self):
        i = self.inst.id
        self.assertEqual(self.merge(Fact(i,1,1))["pending"], ["feasibility","global_lower"])
        self.assertEqual(self.merge(Fact(i,1,1,point=self.point))["pending"], ["global_lower"])
        self.assertEqual(self.merge(Fact(i,1,1,lower=2))["pending"], ["feasibility"])
        self.assertEqual(self.merge(Fact(i,1,1,infeasible=True))["status"], "infeasible")
        for bad in [Fact("different",1,1,lower=0), Fact(i,1,1,lower=0,domain="branch"),
                    Fact(i,1,1,lower=0,domain="scaled"), Fact(i,1,1,point=dict(active=[0],ship=[2])),
                    Fact(i,-1,1), Fact(i,True,1), Fact(i,1,-1), {"lower":0}]:
            with self.assertRaises(Mismatch):
                self.merge(bad)
        a = Fact(i,1,1,point=self.point)
        for b in [Fact(i,1,1,lower=3), Fact(i,1,1,infeasible=True)]:
            for facts in [(a,b),(b,a)]:
                with self.assertRaisesRegex(Mismatch, "/conflict"):
                    self.merge(*facts)
        self.assertEqual(self.merge(a,Fact(i,1,1,lower=Fraction(11,4)))["status"], "optimal")

    def test_whole_tree_replay_blocks_local_bound_and_missing_cost(self):
        raw = b"2 2 5 5 5 10 1 0 100 1 100 0"
        limits = dict(index=1, max_loss=1)
        reports = {k:study(raw, 1, rule=k) for k in limits}
        with patch("tests.p7.facility.solve", side_effect=AssertionError("no search during exchange")):
            r = exchange(raw, limits, reports, 6)
            self.assertEqual(r["providers"], dict(lower="max_loss", upper="index"))
            self.assertEqual(r["usage"], dict(work=6,checks=6))
            self.assertEqual(r["status"], "within_bound")
            self.assertEqual(exchange(raw, limits, reports, 6, saved=r),r)
            with self.assertRaisesRegex(Mismatch, "budget"):
                exchange(raw, limits, reports, 5)
            with self.assertRaisesRegex(Mismatch, "attempts"):
                exchange(raw, limits, {"index":reports["index"]},6)
            with self.assertRaisesRegex(Mismatch, "scope"):
                exchange(raw.replace(b"5 5 ",b"6 5 "), limits, reports, 6)
            bad = deepcopy(reports)
            bad["index"]["lower"] = bad["index"]["nodes"][1]["lower"]
            self.assertNotEqual(bad["index"]["lower"], reports["index"]["lower"])
            with self.assertRaisesRegex(Mismatch,"lower"):
                exchange(raw, limits, bad, 6)
            bad = deepcopy(reports)
            bad["index"]["nodes"][0]["scale"] *= 2
            with self.assertRaisesRegex(Mismatch, "scale"):
                exchange(raw, limits, bad, 6)
