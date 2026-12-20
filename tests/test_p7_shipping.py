"""Kernel tests on the original integer model, including wrong branch and objective."""
from copy import deepcopy
from unittest import TestCase

from formal import kernel
from tests.p7.evidence import Mismatch
from tests.p7.facility import parse, study
from tests.p7.shipping import certify, generate

TINY = b"2 1 5 5 5 7 1 1 2"


class Shipping(TestCase):
    def test_arbitrary_alternatives_cut_and_unchanged_original(self):
        output = certify(parse(TINY),[study(TINY,0),study(TINY,3)])
        names = output["axioms"]
        self.assertIn("Ship.Model.projection",names)
        self.assertIn("Ship.Model.relaxation",names)
        self.assertIn("Ship.Model.excluded",names)
        self.assertIn("optimal1",names)
        self.assertNotIn("optimal0",names)
        self.assertNotIn("twice0",names)
        self.assertEqual(output["scope"]["unique_leaves"],4)
        self.assertEqual(output["scope"]["unit"],5)
        self.assertEqual(output["input_translation"],"host")
        self.assertEqual(output["algorithm_family"],"open")

    def test_split_demand_fractional_cost_and_ratio(self):
        raw = b"2 1 3 4.5 5 6.7 6 1 0"
        trials = [study(raw,k) for k in (0,3)]
        self.assertEqual(trials[0]["status"],"within_bound")
        self.assertEqual(trials[1]["status"],"optimal")
        result = certify(parse(raw),trials)
        self.assertEqual(result["scope"]["unit"],150)
        self.assertIn("twice0",result["axioms"])
        self.assertIn("optimal1",result["axioms"])

    def test_infeasible_root_has_no_fictitious_solution(self):
        raw = b"1 1 1 0 3 4"
        r = certify(parse(raw),[study(raw,1)])
        self.assertIn("impossible0",r["axioms"])
        self.assertNotIn("result0",r["axioms"])

    def test_wrong_original_or_incomplete_paths(self):
        r = study(TINY,3)
        with self.assertRaisesRegex(Mismatch,"instance"):
            generate(parse(TINY.replace(b"5 5 ",b"6 5 ")),[r])
        damaged = deepcopy(r)
        damaged["nodes"].pop()
        with self.assertRaisesRegex(Mismatch,"paths"):
            generate(parse(TINY),[damaged])
        damaged = deepcopy(r)
        damaged["nodes"][-1]["scale"] = 7
        with self.assertRaisesRegex(Mismatch,"unit"):
            generate(parse(TINY),[damaged])

    def test_lean_rejects_changed_decision_price_data_and_bound(self):
        # Bypass host replay deliberately to test the kernel independently.
        r = study(TINY,3)
        src,names,_ = generate(parse(TINY),[r])
        kernel.build(kernel.ROOT)
        self.assertEqual(kernel.check_module(kernel.ROOT,src,names)[0],"accepted")
        for old,new in [
            ("[[1,0]] : List Vec","[[0,0]] : List Vec"),
            ("[true,false] : List Bool","[false,false] : List Bool"),
            ("[25,35] : Vec","[24,35] : Vec"),
            ("[[5,10]] : List Vec","[[6,10]] : List Vec"),
            ("Model.binary original 0 30","Model.binary original 1 30"),
            ("original.Answer opens0 ships0 (30) (30)","original.Answer opens0 ships0 (30) (29)"),
        ]:
            with self.subTest(change=new):
                self.assertEqual(src.count(old),1)
                status,_,log = kernel.check_module(kernel.ROOT,src.replace(old,new),names)
                self.assertNotEqual(status,"accepted")
                self.assertIn("error:",log)
