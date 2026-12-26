"""Exhaustive controls for exchanging complete variable blocks."""
from copy import deepcopy
from itertools import product
import json
from unittest import TestCase

from formal import kernel
from orproof import packed, packing, packing_proposal
from orproof.packing_search import encoded, exact_cost
from tests.p7 import block_neighborhood as bn, block_replay


MODEL = b"""NAME assignment
ROWS
 N price
 E first
 E second
 L one
 L two
 L three
 L spare
COLUMNS
 m 'MARKER' 'INTORG'
 a price 1 first 1
 a one 1
 b second 1 one 1
 c first 1 two 1
 d price 1 second 1
 d two 1
 e first 1 three 1
 f second 1 three 1
 g spare 1
 m 'MARKER' 'INTEND'
RHS
 r first 1 second 1
 r one 1 two 1
 r three 1 spare 1
BOUNDS
 UP u a 1
 UP u b 1
 UP u c 1
 UP u d 1
 UP u e 1
 UP u f 1
 UP u g 1
ENDATA
"""
POINT = b"=obj= 2\na 1\nd 1\ng 1\n"


class Exchange(TestCase):
    def setUp(self):
        self.data = packing_proposal.parse(MODEL)
        self.x = [1,0,0,1,0,0,1]

    def test_separator_without_names(self):
        links,blocks = bn.decompose(self.data)
        self.assertEqual(links,["first","second"])
        self.assertEqual(blocks,[[0,1],[2,3],[4,5]])
        self.assertEqual(bn.groups(self.data,self.x,blocks,links,2,1,17),[(0,1)])
        self.data[1]["first"][1]=1
        del self.data[1]["first"][2]
        with self.assertRaisesRegex(ValueError,"no disjoint"):
            bn.decompose(self.data)

    def test_local_is_exact_slice(self):
        # The fixed variable and the global constant both contribute to the local objective.
        self.data[1]["price"][6]=-3
        self.data[2]["price"]=5
        free = [0,1,2,3]
        local = bn.restrict(self.data,self.x,free)
        feasible = {}
        for bits in product((0,1),repeat=len(free)):
            y = list(bits)+self.x[len(free):]
            try:
                value = exact_cost(self.data,y,"price")
            except ValueError:
                with self.assertRaises(ValueError):
                    exact_cost(local,list(bits),"price")
            else:
                self.assertEqual(bn.restore(self.data,"price",self.x,free,local,list(bits)),(y,value))
                feasible[bits] = value
        self.assertEqual(feasible,{(1,0,0,1):-6,(0,1,1,0):-8})
        with self.assertRaisesRegex(ValueError,"inconsistent restoration"):
            bn.restore(self.data,"price",self.x,[1,0,3,2],local,[0,1,1,0])
        for bad in ([],[2,1],[0,0],[7],[-1]):
            with self.assertRaises(ValueError):
                bn.restrict(self.data,self.x,bad)

    def test_cutoff_preserves_all_improvements(self):
        d = ({"z":"N"},{"z":{0:3,1:-4}},{"z":7},[(-2,3),(-1,5)])
        for limit in range(-34,9):
            tightened = bn.tighten(d,"z",limit)
            for x,y in product(range(-2,4),range(-1,6)):
                if 3*x-4*y-7<=limit:
                    self.assertIsNotNone(tightened)
                    self.assertEqual(exact_cost(tightened,[x,y],"z"),3*x-4*y-7)
        self.assertIsNone(bn.tighten(d,"z",-34))

    def test_recover_and_reject_foreign_edits(self):
        meta = dict(seed=17,width=2,rounds=1,seconds=60)
        events = [dict(links=["first","second"],blocks=[[0,1],[2,3],[4,5]],
                       order=[[0,1]],upper=2,fixed_outside=1,seconds=0.1),
                  dict(iteration=0,group=[0,1],free=[0,1,2,3],previous=2,
                       incumbent=packing.digest(encoded(self.x)),status="HighsModelStatus.kOptimal",
                       budget=59.0,changes=[[0,0],[1,1],[2,1],[3,0]],candidate=0,seconds=0.2)]
        def check(steps):
            trace = b"".join(json.dumps(row).encode()+b"\n" for row in steps)
            return block_replay.decisions(MODEL,POINT,meta,trace)
        self.assertEqual(check(events),b"=obj= 0\na 0\nb 1\nc 1\nd 0\ne 0\nf 0\ng 1\n")
        for case in ("fixed","duplicate","swap","stale","wrong","miss","extra","scope","value"):
            altered = deepcopy(events)
            step = altered[1]
            if case=="fixed": step["changes"].append([6,0])
            if case=="duplicate": step["changes"].append([3,0])
            if case=="swap": step["free"][0:2]=[1,0]
            if case=="stale": step["incumbent"]="0"*64
            if case=="wrong": step["candidate"]=-1
            if case=="miss": altered.pop()
            if case=="extra": altered.append(step)
            if case=="scope": altered[0]["blocks"][0].append(6)
            if case=="value": step["changes"][0][1]=False
            with self.subTest(case=case),self.assertRaises(ValueError):
                check(altered)

    def test_kernel_checks_restoration(self):
        kernel.build(kernel.ROOT)
        built = kernel.lake(kernel.ROOT,"build","ORProof.Mps")
        self.assertEqual(built.returncode,0,built.stdout[-1000:])
        raw = json.dumps(MODEL.decode("ascii"))
        header = next(packed.modules([],{},1))[2]+"\n"+packed.OPTIONS+f"""
open ORProof.SparseBytes
def rawInput : List Nat := {list(MODEL)}
noncomputable def decodedModel := readSparse {raw}
theorem mapping : decode rawInput = .ok decodedModel := checkedEq _ _ (by decide +kernel)
"""
        def check(free,price,new):
            move = (0,free,self.x,[0,1,1,0],2,price,new)
            _,names,body,_ = block_replay.exchange_module([move],7,0,0)
            src = header+body.split("theorem exchangedFromBytes")[0].replace(
                "open ORProof.Neighborhood ORProof.SparseBytes ORProof.Frame",
                "open ORProof.Neighborhood ORProof.SparseBytes")
            src += "\n".join(f"run_cmd ORProof.audit `{n}" for n in names[:-1])+"\n"
            return kernel.audited_module(kernel.ROOT,src,names[:-1])
        free = [0,1,2,3]
        y = [0,1,1,0,0,0,1]
        result,_,log = check(free,0,y)
        self.assertEqual(result,"accepted",log[-1200:])
        for bad in (([0,1,1,3],0,y),(free,1,y),(free,0,y[:-1]+[0])):
            result,_,log = check(*bad)
            self.assertNotEqual(result,"accepted")
            self.assertIn("error: tactic 'decide'",log)
