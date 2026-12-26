"""Coverage, boundary cancellation, corruption and parent-only reuse."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from core.math import Diagnostic
from formal import kernel
from formal.family_parts import Session
from orproof import blocks
from tests.p7.sparse_scale import fixture


class Blocks(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.version = kernel.build(kernel.ROOT)
        if kernel.lake(kernel.ROOT,"build","ORProof.Mps").returncode:
            raise RuntimeError("MPS build")

    def test_boundaries(self):
        raw,point,cert = fixture(5,True)
        with self.assertRaisesRegex(ValueError,"another model"):
            blocks.generate(raw+b"\n",point,cert)
        x,rs,c,k,*_ = blocks.normalize(raw,point,cert)
        parts = list(blocks.pieces(x,rs,c,k,2))
        self.assertTrue(parts[0][3])
        self.assertEqual([r for piece in parts for r in piece[0]],rs)
        self.assertTrue(all(a[3]==b[2] for a,b in zip(parts,parts[1:])))
        self.assertFalse(parts[-1][3])
        self.assertEqual(b"\n".join(blocks.records(raw,3)),raw)

    def test_audit_and_reuse(self):
        raw,point,cert = fixture(5,True)
        with TemporaryDirectory() as t:
            root = Path(t)
            session = Session(root,{"binding":"test"})
            def run(n,data):
                return blocks.check(data,point,cert,root/str(n),4,batch=2,
                                    version=self.version,session=session)
            a = run(0,raw)
            b = run(1,raw)
            self.assertEqual((a["lower"],a["upper"]),(3,3))
            self.assertEqual(len(b["reused"]),len(a["modules"]))
            session._path(b["reused"][0],".olean").write_bytes(b"corrupt")
            with self.assertRaisesRegex(Diagnostic,"E_EVIDENCE"):
                run(2,raw)

    def test_kernel_rejects(self):
        raw,point,cert = fixture(5,True)
        code,names,_ = blocks.generate(raw,point,cert,4)
        self.assertEqual(kernel.audited_module(kernel.ROOT,code,names)[0],"accepted")
        for original,replacement in [
            ("checked0 checked1","checked1 checked0"),
            ("checked0 checked1","checked0 checked0"),
            ("(ORProof.SparseBlocks.merge checked0 checked1)","checked1"),
            ("scan0 scan1","scan1 scan0"),
            ("(1, -1)","(1, -2)"),
            ("def candidate : Point := fun i =>","def candidate : Point := fun i => if i == 1 then 0 else"),
            ("def p0 : Row := [(0, 0)","def p0 : Row := [(0, 1)"),
        ]:
            with self.subTest(before=original,after=replacement):
                bad = code.replace(original,replacement,1)
                self.assertNotEqual(code,bad)
                status,_,log = kernel.audited_module(kernel.ROOT,bad,names)
                self.assertNotEqual(status,"accepted")
                self.assertIn("error:",log)
