"""Verify simple-format transposition, unit embedding, and proof boundaries."""
from copy import deepcopy
from unittest import TestCase

from formal import kernel
from tests.p7.evidence import Mismatch
from tests.p7.facility import parse
from tests.p7.unit_location import certify, generate
from tests.p7.ufl import parse_simple

DATA = b"FILE: test.txt\n3 2 0\n1 4 2 7\n2 3 20 1\n3 6 4 4\n"
POINT = dict(active=[1,1,0],ship=[1,0,0,0,1,0])


class UnitDemand(TestCase):
    def test_simple_format_and_unique_city_assignment(self):
        case = parse_simple(DATA)
        self.assertEqual(case.shape,(3,2))
        self.assertEqual(case.value(POINT),10)
        trial = parse(case.numeric())
        params = dict(trial.parameters)
        self.assertEqual(list(params["demand"]),[1,1])
        self.assertEqual(list(params["capacity"]),[2,2,2])
        self.assertEqual(list(params["rate"]),[2,20,4,7,1,4])
        self.assertEqual(trial.evaluate(POINT).objective,10)
        for k,v in [("active",[1,0,0]),("ship",[1,1,0,0,1,0]),("ship",[0,0,0,0,1,0]),
                    ("ship",[True,0,0,0,1,0])]:
            bad = deepcopy(POINT)
            bad[k] = v
            with self.assertRaises(Mismatch):
                case.value(bad)

    def test_reject_bad_numbering_negative_cost_and_trailing_row(self):
        for raw in (DATA.replace(b"2 3 20",b"1 3 20"),DATA.replace(b"20",b"-1"),
                    DATA.replace(b"2 0\n",b"2 1\n"), DATA+b"10\n",DATA[15:]):
            with self.assertRaises(Mismatch):
                parse_simple(raw)

    def test_unit_theorem_rejects_capacity_demand_and_fee_mutations(self):
        data = parse_simple(DATA)
        r = certify(data,{"one":POINT,"two":POINT})
        self.assertEqual(r["scope"]["claims"]["two"]["theorem"],"verified0")
        self.assertIn("UnitLocation.reverse",r["axioms"])
        self.assertEqual(r["global_lower"],"external_premise")
        src,names,_ = generate(data,{"one":POINT})
        for a,b in [("[2,2,2] : Vec","[2,1,2] : Vec"),("[1,1] : Vec","[2,1] : Vec"),
                    ("assignment0 20 :=","assignment0 21 :="),("[0,1] : List Nat","[2,1] : List Nat")]:
            with self.subTest(change=b):
                self.assertEqual(src.count(a),1)
                status,_,log = kernel.check_module(kernel.ROOT,src.replace(a,b),names)
                self.assertNotEqual(status,"accepted")
                self.assertIn("error:",log)
