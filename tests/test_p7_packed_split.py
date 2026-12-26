"""A single integer split closes two disjoint triangles after rounding."""
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from formal import kernel
from orproof import packed, packed_split, packing, rounding, split_search as split_proposal


MODEL = b"""NAME double
ROWS
 N cost
 L ab
 L bc
 L ac
 L de
 L ef
 L df
COLUMNS
 m 'MARKER' 'INTORG'
 a cost -1 ab 1
 a ac 1
 b cost -1 ab 1
 b bc 1
 c cost -1 bc 1
 c ac 1
 d cost -1 de 1
 d df 1
 e cost -1 de 1
 e ef 1
 f cost -1 ef 1
 f df 1
 m 'MARKER' 'INTEND'
RHS
 r ab 1 bc 1
 r ac 1 de 1
 r ef 1 df 1
BOUNDS
 UP u a 1
 UP u b 1
 UP u c 1
 UP u d 1
 UP u e 1
 UP u f 1
ENDATA
"""
POINT = b"=obj= -2\na 1\nd 1\n"


def split():
    rest = [[3,1],[4,1],[5,1]]
    return dict(model=packing.digest(MODEL),column=0,at=0,cuts=[],
                left=dict(scale=2,multiplier=2,weights=[[1,2]]+rest),
                right=dict(scale=2,multiplier=2,weights=[[0,2],[2,2]]+rest))


def encode(doc):
    return json.dumps(doc).encode()


class Complement(TestCase):
    def test_leaf_ranking_uses_the_weaker_bound(self):
        rows = [({0:1,1:1},1),({1:1,2:1},1),({0:1,2:1},1),
                ({3:1,4:1},1),({4:1,5:1},1),({3:1,5:1},1)]
        def estimate(sign,side):
            return split_proposal.estimate(rows,[(0,1)]*6,dict.fromkeys(range(6),-1),0,0,0,sign,side)
        doc = split()
        self.assertEqual(estimate(1,doc["left"]),-5)
        self.assertEqual(estimate(-1,doc["right"]),-5)
        doc["right"]["multiplier"] = 0
        self.assertEqual(estimate(-1,doc["right"]),-7)
        bad = dict(doc["left"],multiplier=-1)
        with self.assertRaisesRegex(ValueError,"negative split"):
            estimate(1,bad)

    def test_two_triangles(self):
        edges = [(0,1),(1,2),(0,2),(3,4),(4,5),(3,5)]
        # x_i = 1/2 meets all six inequalities and their sum proves cost >= -3.
        twice_x = [1]*6
        self.assertTrue(all(twice_x[i]+twice_x[j]==2 for i,j in edges))
        root = dict(model=packing.digest(MODEL),cuts=[],scale=2,weights=[[i,1] for i in range(6)])
        initial = rounding.check(MODEL,POINT,encode(root))
        self.assertEqual((initial["numerator"],initial["scale"],initial["lower"]),(-sum(twice_x),2,-3))
        best = min(-sum(x) for x in product((0,1),repeat=6)
                   if all(x[i]+x[j]<=1 for i,j in edges))
        self.assertEqual(best,-2)
        with TemporaryDirectory() as t:
            r = packed_split.replay(MODEL,POINT,encode(split()),Path(t)/"proof",jobs=2)
        self.assertEqual((r["lower"],r["upper"],r["status"]),(-2,-2,"kernel_optimal"))
        self.assertEqual(r["modules"][-1]["declarations"][-1],"frameFromBytes")

    def test_missing_or_wrong_leaf(self):
        for name in ("left","right"):
            doc = split()
            del doc[name]
            with self.assertRaisesRegex(ValueError,"both complementary"):
                packed_split.plan(MODEL,POINT,encode(doc))
        with self.assertRaisesRegex(ValueError,"another model"):
            packed_split.plan(MODEL.replace(b"double",b"altered"),POINT,encode(split()))
        doc = split()
        doc["right"]["weights"].append([6,1])
        with self.assertRaisesRegex(ValueError,"invalid leaf"):
            packed_split.plan(MODEL,POINT,encode(doc))
        doc = split()
        doc["right"] = doc["left"]
        *_, bounds, u = packed_split.plan(MODEL,POINT,encode(doc))
        self.assertLess(min(bounds),u)

    def test_shared_cuts(self):
        doc = split()
        doc["cuts"] = [[[0,1,2],[]],[[3,4,5],[]],[[7,7],[]]]
        for side in ("left","right"):
            doc[side]["weights"] = [p for p in doc[side]["weights"] if p[0]<3]+[[8,2]]
        split_proposal.close_dependencies(doc,6)
        self.assertEqual(doc["cuts"],[[[3,4,5],[]],[[6,6],[]]])
        self.assertEqual(doc["right"]["weights"][-1],[7,2])
        waves,*_,bounds,u = packed_split.plan(MODEL,POINT,encode(doc))
        self.assertEqual(bounds,[u,u])
        src = waves[0][0][2]+"\n"+packed.OPTIONS
        src += "\n".join(body for wave in waves[1:] for _,_,body,_ in wave)
        src += "\nrun_cmd ORProof.audit `originalInterval\n"
        kernel.build(kernel.ROOT)
        built = kernel.lake(kernel.ROOT,"build","ORProof.Mps")
        self.assertEqual(built.returncode,0,built.stdout[-1000:])
        def check(code):
            return kernel.audited_module(kernel.ROOT,code,["originalInterval"])
        result,_,log = check(src)
        self.assertEqual(result,"accepted",log[-1200:])
        for old,new,reason in [
            ("cover leftLeaf rightLeaf","cover leftLeaf leftLeaf","application type mismatch"),
            ("ORProof.Split.leaf _ _ 2 2","ORProof.Split.leaf _ _ 2 0","tactic 'decide'"),
            ("ORProof.Half.scale 2 (by decide +kernel) cut7",
             "ORProof.Half.scale 1 (by decide +kernel) cut7","tactic 'decide'"),
        ]:
            with self.subTest(change=old):
                self.assertIn(old,src)
                result,_,log = check(src.replace(old,new,1))
                self.assertNotEqual(result,"accepted")
                self.assertIn("error: "+reason,log)
