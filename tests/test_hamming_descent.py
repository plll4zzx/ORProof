"""Cross-check radius-one descent without relying on a tour or a full product scan."""
from copy import deepcopy
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from core.contracts import check_exit, declare_contract
from core.math import Diagnostic
from core.problem import declare
from core.search.neighborhood import HammingOne, scan, verify
from formal import family_parts, kernel, neighborhood
from frontends import neighborhood_revisions as cli

BASE = kernel.ROOT.parent / "examples/search"
TASK, EDITS = [(BASE / f"{name}.json").read_text(encoding="utf8")
               for name in ("hamming","hamming-edits")]


def signed(direction):
    total = ["+", "a", ["at","b",0]]
    p = declare(dict(schema="orproof.problem.v1", params={"n":"Nat","rate":"Rat"},
                     decisions={"a":dict(type="Int",domain=[-1,1]),
                                "b":dict(type=["Vec","n","Int"],domain=[-1,1]),
                                "c":dict(type=["Vec",0,"Nat"],domain=[0,2])},
                     assumptions=[["<",0,"rate"]], constraints=[["<=",-1,total],["<=",total,1]],
                     objective=["-", ["*","rate",total],["at","b",1]],direction=direction))
    return p.bind(dict(n=2,rate={"rat":[1,2]}))


def point(x):
    return dict(a=x[0],b=list(x[1:]),c=[])


def produce(ins,start,order,budget):
    p = dict(order=order,budget=budget)
    return p,cli.execute(ins,start,moves=HammingOne.bind(ins),**p)


def evidence(ins,start,p,r):
    return neighborhood.generate_coordinates(ins,start,p,r,family_parts.Partition())


class CoordinateDescent(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.lake(kernel.ROOT,"build","ORProof.Hamming","ORProof.Audit","ORProof.Expected").check_returncode()
        cls.ins,cls.contract,cls.moves,cls.start,cls.chain,_ = cli.inputs(TASK,EDITS)

    def audit(self,code,names,ok=True):
        status,_,log = kernel.audited_module(kernel.ROOT,code,names)
        self.assertEqual(status=="accepted",ok,log[-860:])

    def test_ordered_prefixes_and_cold_rebuild(self):
        with TemporaryDirectory(dir=kernel.ROOT/".lake") as folder:
            result, delta = cli.collect(TASK,EDITS,"trial",Path(folder))
        cold,_ = cli.collect(TASK,EDITS,"trial",None)
        self.assertEqual(cold,result)
        vs = result["revisions"]
        runs = [v["run"] for v in vs]
        self.assertEqual([r["used"] for r in runs],[2,12,20,27,0])
        self.assertEqual([r["original_local"] for r in runs],["refuted","open","proved","open","open"])
        self.assertEqual([r["revised_local"] for r in runs],["refuted","open","proved","proved","proved"])
        self.assertEqual(["exit" in r for r in runs],[False,False,True,False,False])
        self.assertEqual(runs[0]["witness"],[0,1])
        self.assertEqual(runs[0]["point"],self.start)
        self.assertEqual(runs[1]["pending"],self.chain[2]["order"][2:])
        self.assertEqual(runs[2]["exit"]["goals"][0]["status"],"proved")
        self.assertIn("host_prefix1",delta[2]["reused"])
        self.assertIn("host_originalLocal",delta[3]["removed"])
        self.assertIn("host_domainLink",delta[3]["reused"])
        self.assertIn("host_allBudgets",delta[3]["rechecked"])
        self.assertIn("host_refuted",vs[0]["proof"]["axioms"])
        self.assertIn("host_lastProposals",vs[2]["proof"]["axioms"])
        self.assertTrue(all(r["global_optimality"]=="open" for r in runs))

    def test_local_not_global_and_no_cross_radius_replay(self):
        p = self.chain[2]
        r = cli.execute(self.ins,self.start,moves=self.moves,**p)
        code,names = evidence(self.ins,self.start,p,r)
        extra = """
theorem betterFarAway :
    ORProof.Hamming.valid model bounds [1,1,0,1,0] = true ∧
    ORProof.Hamming.distance observed.point [1,1,0,1,0] = 4 ∧
    rawCost observed.point = 10 ∧ rawCost [1,1,0,1,0] = 15 := by decide +kernel
run_cmd ORProof.audit `betterFarAway
"""
        self.audit(code+extra,names+["betterFarAway"])
        goal = json.loads(TASK)
        goal["guarantees"][0]["hamming"] = 4
        wider = declare_contract(self.ins.problem,goal,[self.ins])
        out = dict(kind="solution",point=r["point"])
        self.assertEqual(check_exit(wider,self.ins,out)["status"],"refuted")
        with self.assertRaisesRegex(Diagnostic,"E_SCOPE"):
            check_exit(wider,self.ins,dict(out,certificate=r["certificate"]))
        with self.assertRaisesRegex(Diagnostic,"E_SCOPE"):
            cli.inputs(json.dumps(goal),EDITS)
        with self.assertRaisesRegex(Diagnostic,"E_SCOPE"):
            check_exit(self.contract,self.ins,dict(out,point=self.start,certificate=r["certificate"]))
        with self.assertRaisesRegex(Diagnostic,"E_COVERAGE"):
            check_exit(self.contract,self.ins,dict(out,certificate=dict(r["certificate"],rows=[])))

    def test_all_signed_centers_against_direct_product(self):
        # Enumerate feasible neighbors by distance alone, independent of the axis layout.
        triples = [t for t in product(range(-1,2),repeat=3) if abs(t[0]+t[1])<=1]
        value = lambda t: Fraction(t[0]+t[1],2)-t[2]
        order = [[i,k] for i in range(3) for k in range(-1,2)]
        for direction,sign in [("minimize",1),("maximize",-1)]:
            ins = signed(direction)
            moves = HammingOne.bind(ins)
            for x in triples:
                cert = scan(ins,point(x),moves)
                self.assertEqual(len(cert["rows"]),9)
                near = [y for y in triples if sum(i!=j for i,j in zip(x,y))<=1]
                better = {y for y in near if sign*value(y)<sign*value(x)}
                self.assertEqual({tuple(moves.pack(moves.apply(point(x),row["action"])))
                                  for row in verify(ins,point(x),moves,cert)["improving"]},better)
                for actions in [order,order[::-1]]:
                    p,r = produce(ins,point(x),actions,72)
                    y = tuple(r["frames"][-1]["center"])
                    self.assertTrue(r["closed"])
                    self.assertIn(y,triples)
                    self.assertTrue(all(sign*value(y)<=sign*value(z) for z in triples
                                        if sum(i!=j for i,j in zip(y,z))<=1))
                    self.assertEqual(r["used"],9*len(r["frames"]))
                    if x==(0,0,0) and actions==order[::-1]:
                        self.audit(*evidence(ins,point(x),p,r))
                        self.assertEqual(y,(0,-sign,sign))

    def test_infeasible_prices_and_missing_moves_rejected(self):
        ins = signed("minimize")
        start = point((-1,0,1))
        order = [[i,k] for i in range(3) for k in range(-1,2)]
        p,r = produce(ins,start,order,9)
        frame = r["frames"][0]
        self.assertFalse(frame["feasible"][3])
        self.assertEqual(frame["prices"][3],[[1,-1],{"rat":[-2,1]}])
        self.assertEqual(r["point"],start)
        self.audit(*evidence(ins,start,p,r))
        for key,value in [("feasible",True),("prices",[[1,-1],-9])]:
            bad = deepcopy(r)
            bad["frames"][0][key][3] = value
            self.audit(*evidence(ins,start,p,bad),ok=False)
        p,r = produce(ins,point((0,0,0)),order[1:2],1)
        self.assertEqual((r["revised_local"],r["original_local"]),("proved","open"))
        self.assertNotIn("certificate",r)
        r["pending"] = []
        self.audit(*evidence(ins,point((0,0,0)),p,r),ok=False)

    def test_no_cartesian_scan_and_no_partial_upgrade(self):
        ins = declare(dict(schema="orproof.problem.v1",params={},assumptions=[],
                           decisions=dict(x=dict(type=["Vec",48,"Int"],domain=[-1,1])),
                           constraints=[],objective=["sum","i",48,["at","x","i"]],direction="maximize")).bind({})
        contract = declare_contract(ins.problem,json.loads(TASK),[ins])
        moves = HammingOne.bind(ins)
        center = {"x":[1]*48}
        out = dict(kind="solution",point=center)
        self.assertEqual(check_exit(contract,ins,out,limit=144)["status"],"unknown")
        full = scan(ins,center,moves,limit=144)
        checked = check_exit(contract,ins,dict(out,certificate=full),limit=144)
        self.assertEqual((checked["status"],checked["goals"][0]["checked"]),("exit_checked",144))
        self.assertEqual(checked["conclusion"],"feasible")
        sample = scan(ins,center,moves,[[0,1]])
        with self.assertRaisesRegex(Diagnostic,"E_COVERAGE"):
            check_exit(contract,ins,dict(out,certificate=sample))
        with self.assertRaisesRegex(Diagnostic,"E_BUDGET"):
            check_exit(contract,ins,dict(out,certificate=full),limit=143)
        for a in [[-1,0],[48,0],[0,2],[0,True]]:
            with self.assertRaisesRegex(Diagnostic,"E_ACTION"):
                moves.apply(center,a)

    def test_empty_box_and_sole_deleted_improvement(self):
        for size in [0,1]:
            ins = declare(dict(schema="orproof.problem.v1",params={},assumptions=[],
                               decisions=dict(x=dict(type=["Vec",size,"Int"],domain=[-1,0])),
                               constraints=[],objective=["sum","i",size,["at","x","i"]],direction="minimize")).bind({})
            start = dict(x=[0]*size)
            p,r = produce(ins,start,[[0,0]] if size else [],size)
            self.assertEqual(r["original_local"],"open" if size else "proved")
            self.assertEqual(r["revised_local"],"proved")
            self.assertEqual(r["pending"],[[0,-1]] if size else [])
            code,names = evidence(ins,start,p,r)
            if size:
                code += """
theorem lost : ¬originalGoal observed.point := by
  intro h
  have step := h [-1] (by decide +kernel) (by decide +kernel)
  revert step
  decide +kernel
run_cmd ORProof.audit `lost
"""
                names += ["lost"]
            self.audit(code,names)
