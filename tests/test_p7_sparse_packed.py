"""Kernel and runtime linkage of packed lower bounds, including corruption."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from formal import kernel
from orproof import packed, packing
from tests.p7.sparse_scale import fixture
from tests.test_p7_packing import MODEL, POINT, cert


class Packed(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        if kernel.lake(kernel.ROOT,"build","ORProof.Mps").returncode:
            raise RuntimeError("MPS build")

    def test_byte_proof(self):
        raw = MODEL.replace(b"rhs AC 1",b"rhs AC 1 cost -3")
        with TemporaryDirectory() as t:
            r = packed.replay(raw,POINT,cert(raw),Path(t)/"run",1,2,from_bytes=True)
            self.assertEqual((r["status"],r["lower"],r["offset"]),("kernel_lower",2,3))
            self.assertEqual(r["primal"],"unchecked")
            self.assertIn("packedFromBytes",r["modules"][-1]["declarations"])
            self.assertEqual(r["source_rows"],[[0,1,2],[]])

    def test_runtime_link(self):
        args = fixture(5,True)
        with TemporaryDirectory() as t:
            r = packed.replay(*args,Path(t)/"good")
            self.assertEqual((r["linkage"],r["lower"],r["original_model_kernel_proof"]),("runtime",3,"open"))
            self.assertNotIn("packedFromBytes",r["modules"][-1]["declarations"])
            ts,d = packed.project(*args)
            d["refs"][0] = [1]
            with patch.object(packed,"project",return_value=(ts,d)), self.assertRaisesRegex(ValueError,"linkage failed"):
                packed.replay(*args,Path(t)/"bad")
            self.assertFalse((Path(t)/"bad/report.json").exists())

    def test_kernel_refuses_changes(self):
        ts,d = packed.project(MODEL,POINT,cert())
        parts = list(packed.modules(ts,d,1,MODEL))
        names = [n for _,ns,_ in parts for n in ns]
        code = parts[0][2]+packed.OPTIONS+"".join(s for _,_,s in parts[1:])
        code += "".join(f"run_cmd ORProof.audit `{n}\n" for n in names)
        status,_,log = kernel.audited_module(kernel.ROOT,code,names)
        self.assertEqual(status,"accepted",log[-1200:])
        for old,new in [
            ("[[0, 1, 2], []]","[[0, 1, 0], []]"),
            ("0x5 0x7","0x5 0x6"),
            ("(-1 : Int) ≤ cost","(0 : Int) ≤ cost"),
            ("a cost -1 AB 1","a cost -2 AB 1"),
            ("linked m 3 3","linked m 3 4"),
            ("[0x0] (-1)","[0x1] (-1)"),
        ]:
            with self.subTest(old=old):
                bad = code.replace(old,new)
                self.assertNotEqual(bad,code)
                status,_,log = kernel.audited_module(kernel.ROOT,bad,names)
                self.assertNotEqual(status,"accepted")
                self.assertIn("error:",log)

    def test_arithmetic(self):
        for j in (0,64,34247):
            mask = 1<<j
            a,b = packed.multiply(2**64-1,mask),[mask]
            self.assertEqual(packed.add(a,b),[0]*64+[mask])
            self.assertEqual(packed.slack(packed.add(a,b),b),a+[0])
            with self.assertRaisesRegex(ValueError,"negative objective"):
                packed.slack(b,a)
        raw,point,c = fixture(3)
        doc = json.loads(c)
        doc["scale"] = 2**64
        with self.assertRaisesRegex(ValueError,"64-bit"):
            packed.project(raw,point,json.dumps(doc).encode())
        changed = raw.replace(b"r0 1",b"r0 2",1)
        doc = json.loads(c)
        doc["model_sha256"] = packing.digest(changed)
        with self.assertRaisesRegex(ValueError,"signed unit"):
            packed.project(changed,point,json.dumps(doc).encode())
