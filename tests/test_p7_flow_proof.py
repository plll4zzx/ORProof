"""Kernel regressions for flow optimality and infeasibility, including nonzero lower capacities."""
from fractions import Fraction
from unittest import TestCase

from core.math import canonical, scalar
from formal import kernel
from library.flow import Arc, Network, solve
from tests.p7.facility import parse, study
from tests.p7.flow_proof import certify, collect, generate


class FlowProof(TestCase):
    def test_scaled_cost_cut_and_duplicate_nodes(self):
        raw = b"2 1 3 4.5 5 6.7 1 1 0"
        r = study(raw, 3)
        cases,refs = collect(parse(raw), [r,r])
        self.assertEqual(len(cases), 5)
        self.assertEqual(refs[0],refs[1])
        result = certify(cases)
        rows = [s for batch in result["batches"] for s in batch["scopes"]]
        # Closed fees do not enter the network or its offset.
        self.assertEqual([row.get("unit") for row in rows], [50,2,10,None,2])
        for row in rows:
            if row["kind"] == "potential":
                self.assertEqual(Fraction(row["value"],row["scale"]) + scalar("Rat",row["offset"],""),
                                 scalar("Rat",row["lower"],""))
        self.assertEqual(rows[3]["kind"], "cut")
        self.assertIn("Net3.excluded", result["batches"][0]["axioms"])
        self.assertEqual(result["network_proofs"], "accepted")

    def test_lower_capacity_parallel_edges_and_forced_inflow_cut(self):
        net = Network((2,-2),(Arc(0,1,1,2,4), Arc(0,1,0,1,2)))
        cut = Network((0,0),(Arc(1,0,1,1,3),))
        self.assertEqual(solve(cut)["kind"],"cut")
        cases = [(net,solve(net),3,Fraction(1,2),canonical(Fraction(5,2))),
                 (cut,solve(cut),1,Fraction(0),None)]
        result = certify(cases)
        self.assertEqual(result["batches"][0]["scopes"][0]["value"],6)
        self.assertEqual(result["batches"][0]["scopes"][0]["unit"],6)
        self.assertIn("Net1.excluded",result["batches"][0]["axioms"])

    def test_kernel_rejects_price_capacity_balance_scale_and_cut_mutations(self):
        net = Network((2,-2),(Arc(0,1,0,4,3),))
        cut = Network((2,-2),(Arc(0,1,0,1,3),))
        cases = [(net,dict(network=net.id,kind="potential",flow=[2],potential=[0,3]),
                  2,Fraction(1,3),canonical(Fraction(10,3))),
                 (cut,solve(cut),1,Fraction(0),None)]
        src,names,*_ = generate(cases)
        kernel.build(kernel.ROOT)
        self.assertEqual(kernel.check_module(kernel.ROOT,src,names)[0],"accepted")
        for old,new in [("[0,3] : Vec","[0,4] : Vec"),
                        ("0,1,0,4,3","0,1,0,1,3"),
                        ("answer : Vec := [2]","answer : Vec := [1]"),
                        ("supply 3 (2) (20)","supply 2 (2) (20)"),
                        ("supply 3 (2) (20)","supply 3 (0) (20)"),
                        ("0,1,0,1,3","0,1,0,2,3")]:
            with self.subTest(change=new):
                self.assertEqual(src.count(old),1)
                status,_,log = kernel.check_module(kernel.ROOT,src.replace(old,new),names)
                self.assertNotEqual(status,"accepted")
                self.assertIn("decide", log)
