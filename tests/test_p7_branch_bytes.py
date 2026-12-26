"""Raw MPS with fractional LP optimum zero and integer optimum one."""
from pathlib import Path
import json
from tempfile import TemporaryDirectory
from unittest import TestCase
from orproof import branch_bytes as branch
from orproof.packing import digest
from formal import kernel

MODEL = b"""NAME split
ROWS
 N cost
 G a
 G b
COLUMNS
 m 'MARKER' 'INTORG'
 x a 2 b -2
 y a 1 b 1
 y cost 1
 m 'MARKER' 'INTEND'
RHS
 r a 1 b -1
BOUNDS
 UP u x 1
 UP u y 2
ENDATA
"""


def packet():
    def leaf(i):
        return dict(weights=[[0,2],[i,1]],factor=1,numerator=1)
    return dict(model_sha256=digest(MODEL),point=[0,1],value=1,bound=1,
                tree=dict(split=[[1,1]],at=0,left=leaf(1),right=leaf(2)))


class Branch(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        if kernel.lake(kernel.ROOT,"build","ORProof.Mps").returncode:
            raise RuntimeError("MPS build")

    def test_cut_and_empty_child(self):
        raw = b"""NAME ceil
ROWS
 N cost
 G a
COLUMNS
 m 'MARKER' 'INTORG'
 x a 2 cost 1
 m 'MARKER' 'INTEND'
RHS
 r a 3
BOUNDS
 UP u x 3
ENDATA
"""
        leaf = dict(weights=[[0,1]],factor=1,numerator=2)
        cut = dict(weights=[[0,1]],factor=2,numerator=3,cut=[[1,1]],lower=2,next=leaf)
        split = dict(split=[[1,1]],at=1,left=dict(weights=[[0,2],[1,1]],contradiction=1),right=leaf)
        for tree in (cut,split):
            p = dict(model_sha256=digest(raw),point=[2],value=2,bound=2,tree=tree)
            src,names = branch.generate(raw,json.dumps(p).encode())
            status,_,log = kernel.audited_module(kernel.ROOT,src,names)
            self.assertEqual(status,"accepted",log[-1000:])

    def test_complete(self):
        with TemporaryDirectory() as root:
            r = branch.prove(MODEL,json.dumps(packet()).encode(),Path(root)/"replay")
            self.assertEqual(r["status"],"kernel_optimal")
            self.assertIn("branchEnd",r["axioms"])

    def test_relax_decompose(self):
        from tests.p7.sparse_scale import fixture
        raw = fixture(2)[0]
        def item(i):
            return dict(rows=[i],cost=[[i+1,1]],bound=1,
                        tree=dict(weights=[[0,1]],factor=1,numerator=1))
        p = dict(model_sha256=digest(raw),point=[1,1],value=2,bound=2,
                 tree=dict(keep=[0,1],next=dict(sum=[item(0),item(1)])))
        for expected in (True,False):
            src,names = branch.generate(raw,json.dumps(p).encode())
            status,_,log = kernel.audited_module(kernel.ROOT,src,names)
            self.assertEqual(status=="accepted",expected,log[-1000:])
            if not expected:
                self.assertIn("error:",log)
            p["tree"]["next"]["sum"][1] = item(0)

    def test_infeasible_root(self):
        raw = MODEL.replace(b"UP u y 2",b"UP u y 0")
        p = packet()
        for side,i in [("left",1),("right",2)]:
            p["tree"][side] = dict(weights=[[0,2],[i,1],[6,1]],contradiction=1)
        doc = dict(model_sha256=digest(raw),tree=p["tree"])
        with TemporaryDirectory() as root:
            r = branch.prove(raw,json.dumps(doc).encode(),Path(root)/"replay")
            self.assertEqual(r["status"],"kernel_infeasible")

    def test_broken(self):
        p = packet()
        del p["tree"]["right"]
        with self.assertRaisesRegex(ValueError,"incomplete branch"):
            branch.generate(MODEL,json.dumps(p).encode())
        p = packet()
        p["tree"]["right"]["weights"][0][1] = 1
        src,names = branch.generate(MODEL,json.dumps(p).encode())
        status,_,log = kernel.audited_module(kernel.ROOT,src,names)
        self.assertNotEqual(status,"accepted")
        self.assertIn("error:",log)
