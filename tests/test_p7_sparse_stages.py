"""Staged MPS composition, original-row cuts, local scope and tree boundaries."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from formal import kernel
from orproof import blocks
from orproof.sparse_bytes import LIB
from tests.p7.sparse_scale import fixture
from tests.test_p7_packing import MODEL, POINT, cert


class Stages(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        if kernel.lake(kernel.ROOT,"build","ORProof.Mps").returncode:
            raise RuntimeError("MPS build")

    def audit(self,code,names,valid=True):
        status,_,log = kernel.audited_module(kernel.ROOT,code,names)
        self.assertEqual(status=="accepted",valid,log[-1200:])
        if not valid:
            self.assertIn("error:",log)

    def test_index(self):
        src = "".join((LIB/f).read_text(encoding="utf8") for f in ("RawMps.lean","SparseIndex.lean"))
        name = "ORProof.RawMps.indexUpdate"
        self.audit(src+f"run_cmd ORProof.audit `{name}\n",[name])

    def test_tree_with_two_cuts(self):
        d = json.loads(cert())
        d["triangles"] *= 2
        d["scale"] *= 2
        certificate = json.dumps(d).encode()
        with TemporaryDirectory() as t, patch.object(blocks,'INLINE_BYTES',0):
            r = blocks.check(MODEL,POINT,certificate,Path(t)/"run",2,balanced=True)
            self.assertEqual((r["status"],r["cuts"],r["lower"],r["upper"]),("kernel_optimal",2,-1,-1))
            self.assertTrue({"cut0","cut1","mapping","fromBytes"}<=set(r["declarations"]))
            self.assertTrue({"columns","coefficients","residuals","cut"}<={m["stage"] for m in r["modules"]})

    def test_local_scope(self):
        with TemporaryDirectory() as t:
            r = blocks.local_cut(MODEL,POINT,cert(),Path(t)/"cut",0)
            self.assertEqual(r["status"],"local_implication")
            self.assertEqual(r["original_model_kernel_proof"],"open")
            self.assertNotIn("fromBytes",r["axioms"])
            with self.assertRaises(ValueError):
                blocks.local_cut(MODEL,POINT,cert(),Path(t)/"bad",1)
        src,names,_ = blocks.generate(MODEL,POINT,cert(),2,normalized=True,balanced=True)
        self.assertNotIn("fromBytes",names)
        self.assertNotIn("theorem mapping",src)
        self.audit(src,names)

    def test_bad_steps(self):
        code,names,_ = blocks.generate(MODEL,POINT,cert(),4,balanced=True)
        self.audit(code,names)
        for old,new in [
            ("single baseRows [(0, 1)", "single baseRows [(2, 1)"),
            ("moreCols sec ruleData 0 8","moreCols sec ruleData 0 7"),
            ("moreMatrix layout 0 3","moreMatrix layout 0 2"),
            ("fuse [(1, -1)", "fuse [(1, -2)"),
            ('input0 := byteTermOf "NAME warehouse','input0 := byteTermOf "NAME changed'),
        ]:
            with self.subTest(change=old):
                altered = code.replace(old,new,1)
                self.assertNotEqual(altered,code)
                self.audit(altered,names,False)

    def test_parser_checkpoints(self):
        with patch.object(blocks,"RECORD_BATCH",1):
            src,names,_ = blocks.generate(MODEL,POINT,cert(),4)
        self.assertTrue({"sectionsStep2","rulesStep3","valuesStep2","limitsStep3"}<=set(names))
        self.audit(src,names)
        broken = src.replace("sec.bounds 2 1 limitsState2","sec.bounds 2 1 limitsState1",1)
        self.assertNotEqual(src,broken)
        self.audit(broken,names,False)

    def test_parser_rejects_invalid_suffix(self):
        raw = (LIB/"RawMps.lean").read_text(encoding="utf8")
        cases = [
            MODEL+b" L extraneous\n",MODEL.replace(b"ENDATA",b""),
            MODEL.replace(b"rhs AC 1",b"other AC 1"),MODEL.replace(b"rhs AC 1",b"rhs AB 1"),
            MODEL.replace(b"UP u c",b"UP v c"),MODEL.replace(b"UP u c",b"UP u a"),
            MODEL.replace(b"L AC",b"L AB"),MODEL.replace(b"N cost",b"L cost"),
        ]
        decls = []
        for i,model in enumerate(cases):
            decls.append(f"invalid{i}")
            raw += f"""
theorem invalid{i} : (match ORProof.RawMps.layout {json.dumps(model.decode())} with
    | .ok _ => false | .error _ => true) = true := by decide +kernel
run_cmd ORProof.audit `invalid{i}
"""
        self.audit(raw,decls)

    def test_plan(self):
        for data in (fixture(23,True),(MODEL,POINT,cert())):
            for size in [1,7,64]:
                p = blocks.plan(*data,size)
                self.assertEqual(p["status"],"unverified_plan")
                for tree in [False,True]:
                    code,names,info = blocks.generate(*data,size,balanced=tree)
                    self.assertEqual(p["blocks"],info["blocks"])
                    with self.assertRaisesRegex(ValueError,"incomplete root audit"):
                        list(blocks.Parts(2).modules(code.replace("run_cmd ORProof.audit `fromBytes",""),names,"test"))
        with self.assertRaisesRegex(ValueError,"nonzero final boundary"):
            blocks.reduction([[(1,-2)],[(1,1)]],2)
