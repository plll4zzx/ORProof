"""Joint bounds, exact row coverage, and distinct decoding trust levels."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from formal import kernel
from orproof import blocks, frame
from tests.p7.sparse_scale import fixture
from tests.test_p7_packing import MODEL, POINT, cert


class Frame(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        if kernel.lake(kernel.ROOT,"build","ORProof.Mps").returncode:
            raise RuntimeError("MPS build")

    def test_staged(self):
        # A box cannot stand in for a strictly positive lower bound.
        raw = MODEL.replace(b" UP u a",b" LO u a 1\n UP u a")
        # No triangle: use just the original bounds and a positive price.
        raw = raw.replace(b"cost -1",b"cost 1").replace(b"rhs AC 1",b"rhs AC 1 cost -2")
        doc = json.loads(cert(raw))
        doc["triangles"] = []
        with TemporaryDirectory() as t, patch.object(blocks,"RECORD_BATCH",1):
            r = frame.replay(raw,b"=obj= 3\na 1\n",json.dumps(doc).encode(),
                             Path(t)/"good",batch=2,size=2,jobs=2,mode="staged")
        self.assertEqual((r["status"],r["lower"],r["upper"]),("kernel_optimal",3,3))
        decls = [n for m in r["modules"] for n in m["declarations"]]
        self.assertTrue({"scan0","valuesStep2","extent0","extent1","fullIndex","mapping","lines9","completeLink","frameFromBytes"}<=set(decls))

    def test_normalized_and_runtime(self):
        raw,point,c = fixture(5,True)
        weak = json.loads(c)
        weak["weights"] = {}
        with TemporaryDirectory() as t:
            r = frame.replay(raw,point,json.dumps(weak).encode(),Path(t)/"unlinked",mode="normalized")
            self.assertEqual((r["status"],r["lower"],r["upper"]),("normalized_bounds",0,3))
            self.assertIsNone(r["driver"])
            self.assertEqual(r["original_model_kernel_proof"],"open")
            r = frame.replay(raw,point,c,Path(t)/"linked")
            self.assertEqual((r["linkage"],r["status"],r["upper"]),("runtime","normalized_optimal",3))
            self.assertEqual(r["original_model_kernel_proof"],"open")
            self.assertTrue(r["driver"])
            self.assertEqual((Path(t)/"linked/link.log").read_text().strip(),"projection_checked")

    def test_kernel_rejects_corruption(self):
        waves,_ = frame.plan(blocks.normalize(MODEL,POINT,cert()),1,3,MODEL)
        names = []
        text = ""
        for wave in waves:
            for _,ns,body,deps in wave:
                text += (frame.packed.OPTIONS if deps else "")+body+"\n"
                names.extend(ns)
        text += "".join(f"run_cmd ORProof.audit `{name}\n" for name in names)
        status,_,log = kernel.audited_module(kernel.ROOT,text,names)
        self.assertEqual(status,"accepted",log[-1200:])
        for old,new in [
            ("chosen : Nat := 0x1","chosen : Nat := 0x3"),
            ("[([0], []), ([], [])","[([], []), ([], [])"),
            ("Tree.box 0 3 1","Tree.box 0 2 1"),
            ("Tree.fork 3 fragment0","Tree.fork 4 fragment0"),
            ("[[0, 1, 2]]","[[0, 1, 0]]"),
            ("chosen chargesList (0) (-1) (-1)","chosen chargesList (0) (-1) (-2)"),
            ("UP u c 1","UP u c 2"),
            ("a cost -1 AB 1","a cost -2 AB 1"),
        ]:
            with self.subTest(change=old):
                bad = text.replace(old,new)
                self.assertNotEqual(text,bad)
                status,_,log = kernel.audited_module(kernel.ROOT,bad,names)
                self.assertNotEqual(status,"accepted")
                self.assertIn("error:",log)

    def test_refuses_unsupported_data(self):
        with self.assertRaisesRegex(ValueError,"binary candidate"):
            frame.plan(blocks.normalize(MODEL,POINT.replace(b"a 1",b"a 2"),cert()),1,2)
        with self.assertRaisesRegex(ValueError,"another model"):
            blocks.normalize(MODEL+b"\n",POINT,cert())
        # A zero-price, unweighted row still has to be represented and verified.
        raw = MODEL.replace(b" L AC",b" L other\n L AC").replace(b" a AC 1",b" a AC 1 other 2")
        with self.assertRaisesRegex(ValueError,"signed unit"):
            frame.plan(blocks.normalize(raw,POINT,cert(raw)),1,2)
        with self.assertRaisesRegex(ValueError,"positive batch"):
            frame.plan(blocks.normalize(MODEL,POINT,cert()),1,0)

    def test_sparse_literal(self):
        m = (1<<34247) | (1<<68) | 1
        self.assertEqual(list(frame.indices(m)),[0,68,34247])
        self.assertEqual(frame.bits(m),'(indices% "0,68,34247")')
