"""Synthetic CAP regression: split demand, exact arithmetic, exhaustive oracle and proof damage."""
from copy import deepcopy
from fractions import Fraction
from itertools import product
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic, scalar
from tests.p7.evidence import Mismatch
from tests.p7.facility import cap41, parse, study


def number(value):
    return scalar("Rat", value, "/cost")


class Facility(TestCase):
    def test_single_customer_needs_two_openings(self):
        raw = b"2 1  1 3.25  1 4  2 .00000 1.50"
        report = study(raw, 10)
        self.assertEqual(report["status"], "optimal")
        self.assertEqual(report["decision"], dict(active=[1,1], ship=[1,1]))
        self.assertEqual(number(report["upper"]), 8)
        self.assertEqual(report["lower"], report["upper"])
        with patch("tests.p7.facility.solve", side_effect=AssertionError("search during replay")):
            self.assertEqual(study(raw, 10, report), report)

    def test_all_box_decisions_against_small_exhaustive_oracle(self):
        for c0,c1,opening in product(range(1,5),range(1,5),(0,2,5)):
            raw = f"2 2 {c0} {opening} {c1} 1.5 2 1 5 2 4 2".encode()
            # Customer A sends a units to site 0, B sends b. Costs in whole-order units.
            choices = [opening*u+Fraction(3,2)*v + Fraction(a+5*(2-a)+4*b+2*(2-b),2)
                       for u,v in product((0,1),repeat=2) for a,b in product(range(3),repeat=2)
                       if a+b <= u*c0 and 4-a-b <= v*c1]
            root, full = study(raw,0), study(raw,3)
            self.assertEqual(study(raw,3,full),full)
            if not choices:
                self.assertEqual(full["status"], "infeasible")
                self.assertIsNone(full["decision"])
                continue
            self.assertEqual(full["status"], "optimal")
            self.assertEqual(number(full["upper"]), min(choices))
            self.assertLessEqual(number(root["lower"]), min(choices))
            self.assertGreaterEqual(number(root["upper"]), min(choices))

    def test_coverage_missing_child_or_falsified_price(self):
        raw = b"2 1  5 5  5 7  1 1 2"
        report = study(raw, 3)
        self.assertGreater(len(report["nodes"]), 1)
        bad = deepcopy(report)
        bad["nodes"].pop()
        with self.assertRaisesRegex(Mismatch, "missing covered region"):
            study(raw, 3, bad)
        bad = deepcopy(report)
        bad["nodes"][0]["certificate"]["potential"][0] += 100
        with self.assertRaisesRegex(Diagnostic, "E_REDUCED_COST"):
            study(raw, 3, bad)
        bad = deepcopy(report)
        bad["decision"]["active"][0] = 0
        with self.assertRaisesRegex(Mismatch, "/decision"):
            study(raw, 3, bad)
        with self.assertRaisesRegex(Mismatch, "/scope"):
            study(raw.replace(b"5 5", b"5 6"), 3, report)
        with self.assertRaisesRegex(Mismatch, "/scope"):
            study(raw, 0, report)

    def test_format_and_pinned_data_rejections(self):
        for raw in (b"1 1 capacity 1 2 3", b"1 1 2 1 0 3", b"1 1 1 -1 1 3",
                    b"1 1 2 1 2", b"1 1 1 0 1 1 extra", b"1 1 2 0 2.5 0"):
            with self.assertRaises(Mismatch):
                parse(raw)
        with self.assertRaisesRegex(Mismatch, "/data"):
            cap41(b"1 1 2 1 2 3")
