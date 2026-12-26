"""Lean point observations on raw MPS bytes. No optimality claim."""
import gzip
from hashlib import sha256
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless

from benchmarks.miplib.llm4mip import registered
from checks.freeze import ROOT


SOURCE = ROOT/"library/p7/SparsePoint.lean"
MODEL = """NAME toy
ROWS
 N obj
 E balance
 G floor
 L cap
COLUMNS
    m 'MARKER' 'INTORG'
    x obj 2 balance 1
    x cap 1
    m 'MARKER' 'INTEND'
    y obj 0.25 balance 1
    y floor 1
RHS
    rhs balance 3 floor 2
    rhs cap 1
BOUNDS
 UP b x 1
 LO b y 2
ENDATA
"""
POINT = "=obj= 2.5\nx 1\ny 2\n"


class PointReplay(TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name)

    def check(self,model,point,code,token):
        (self.work/"model.mps").write_bytes(model)
        (self.work/"point.sol").write_bytes(point)
        r = subprocess.run(["lean","--run",str(SOURCE),"model.mps","point.sol"],
                           cwd=self.work,capture_output=True,encoding="utf8",timeout=180)
        self.assertEqual(r.returncode,code,r.stderr+r.stdout)
        self.assertIn(token,r.stderr if code else r.stdout)
        if code:
            self.assertNotIn("point_checked",r.stdout)
        else:
            self.assertIn("optimality=open",r.stdout)

    def test_observations_and_rejections(self):
        self.check(MODEL.encode(),POINT.encode(),0,"rows=3 columns=2 nonzeros=4 objective=5/2")
        for src,dst,reason in [("x 1","x 1e-15","nonintegral x"),("y 2","y 1","lower bound y"),
                               ("x 1","x 2","upper bound x"),("y 2","y 3","row balance"),
                               ("2.5","2.50000001","objective"),("y 2","x 1","duplicate coordinate"),
                               ("y 2","q 2","unknown coordinate"),("y 2","y 1e100","large exponent")]:
            with self.subTest(reason=reason):
                self.check(MODEL.encode(),POINT.replace(src,dst).encode(),1,reason)
        for src,dst,reason in [("rhs cap 1","rhs cap 0","row cap"),("floor 2","floor 3","row floor"),
                               ("ENDATA","RANGES","unexpected section"),("cap 1\n    m","balance 1\n    m","duplicate coefficient"),
                               ("UP b x 1","UP b x 1\n UP b x 1","duplicate bound")]:
            with self.subTest(reason=reason):
                self.check(MODEL.replace(src,dst).encode(),POINT.encode(),1,reason)

    @skipUnless(os.getenv("ORPROOF_LLM4MIP_POINTS"),"requires public MPS and SOL files")
    def test_public_points(self):
        directory = Path(os.environ["ORPROOF_LLM4MIP_POINTS"])
        for row,sol_id,code,message in zip(registered()[:2],[
            "eb1fa0b999eb9be56e7ba4e3862a8198120736dbfa2623ff886e6a5442425685",
            "9c4989afb77e41b61cb49c04915c7c7a59bdf8e9cfd184ba0353a0a687f00089"],
            [1,0],["nonintegral XHC(LD_LD_80000.000000__Berlin_Hamburg)",
                   "rows=51872 columns=496 nonzeros=209792 objective=48180"],strict=True):
            key = row["name"]
            mps = (directory/(key+".mps.gz")).read_bytes()
            sol = (directory/(key+".sol.gz")).read_bytes()
            self.assertEqual(sha256(mps).hexdigest(),row["local_model"]["gzip_sha256"])
            self.assertEqual(sha256(sol).hexdigest(),sol_id)
            model = gzip.decompress(mps)
            self.assertEqual(sha256(model).hexdigest(),row["local_model"]["mps_sha256"])
            self.check(model,gzip.decompress(sol),code,message)
