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

    def test_stream(self):
        # Split an active integer column across fragments, keep CRLF, omit final LF.
        raw = (b"* comment\n"*247+MODEL.rstrip()).replace(b"\n",b"\r\n")
        with TemporaryDirectory() as t:
            doc = frame.replay(raw,POINT,cert(raw),Path(t)/"checked",mode="stream",jobs=2)
        self.assertEqual((doc["status"],doc["original_model_kernel_proof"],doc["driver"]),
                         ("kernel_optimal","optimal",None))
        self.assertEqual(doc["lower"],-1)
        decls = [n for m in doc["modules"] for n in m["declarations"]]
        self.assertTrue({"scan8","edge0","edge1","variables0","matrix0","rows0","rowsOK",
                         "domain3","prices3","mapping","frameFromBytes"}<=set(decls))

    def test_stream_rejects_substitution(self):
        raw = b"* comment\n"*23+MODEL.rstrip().replace(b" L AB",b" E AB").replace(b" L BC",b" G BC")
        chunks = blocks.records(raw,32)
        self.assertEqual(len(chunks),2)
        lib = frame.packed.LIB
        src = frame.packed.sparse_bytes.library()
        for name in ("SparseStream","SparseBlocks","SparseStages","SparseAssembly"):
            src += (lib/(name+".lean")).read_text(encoding="utf8")
        src += blocks.OPTIONS
        src += "\n".join(blocks.byte_chunk(i,c) for i,c in enumerate(chunks))+"\n"
        src += "\n".join(code for _,_,code in frame.stream_mapping(chunks,["a","b","c"],window=1,width=2))+"\n"
        src += "run_cmd ORProof.audit `mapping\n"
        names = ["mapping"]
        status,_,log = kernel.audited_module(kernel.ROOT,src,names)
        self.assertEqual(status,"accepted",log[-1000:])
        # Keep the byte declarations and token proofs intact in every mutation.
        before,sep,proposal = src.partition(":= streamProposal ")
        self.assertTrue(sep)
        for old,new in [
            ("a cost -1 AB 1","a cost -2 AB 1"),
            ("UP u c 1","UP u c 2"),
            ("Segment token1 (proposal.atStep 0)","Segment token1 ORProof.SparseStream.initial"),
            ("Segment token1","Segment token0"),
            ("Columns streamLayout 2 1","Columns streamLayout 1 1"),
            ("(proposal.matrix 0) (proposal.matrix 1)","(proposal.matrix 0) (proposal.matrix 0)"),
            ('streamLayout 0 2 ["a", "b"]','streamLayout 0 2 ["b", "a"]'),
            ("(proposal.matrix 1) 0 2 (proposal.batch 0)",
             "(proposal.matrix 1) 0 2 ((proposal.batch 0).drop 1)"),
            ("(proposal.matrix 1) 2 1 (proposal.batch 1)",
             "(proposal.matrix 1) 2 1 (proposal.batch 0)"),
        ]:
            with self.subTest(change=old):
                self.assertEqual(proposal.count(old),1)
                bad = before+sep+proposal.replace(old,new)
                status,_,log = kernel.audited_module(kernel.ROOT,bad,names)
                self.assertNotEqual(status,"accepted")
                edges = {
                    "a cost -1 AB 1": "initial token0 = Except.ok (proposal.atStep 0)",
                    "UP u c 1": "(proposal.atStep 0) token1 = Except.ok (proposal.atStep 1)",
                    "Segment token1 (proposal.atStep 0)": "initial token1 = Except.ok (proposal.atStep 1)",
                    "Segment token1": "(proposal.atStep 0) token0 = Except.ok (proposal.atStep 1)",
                }
                if old in edges:
                    self.assertIn("error: application type mismatch\n  one rfl",log)
                    self.assertIn("feed "+edges[old],log)
                    self.assertIn("ORPROOF_FORBIDDEN sorryAx",log)
                else:
                    self.assertIn("error: tactic 'decide'",log)

    def test_stream_each_record(self):
        # A single-record window forces an active column to survive a split,
        # then rolls it into the closed tail. RHS values cross windows too.
        chunks = blocks.records(MODEL,1)
        lib = frame.packed.LIB
        code = frame.packed.sparse_bytes.library()
        for name in ("SparseStream","SparseBlocks","SparseStages","SparseAssembly"):
            code += (lib/(name+".lean")).read_text(encoding="utf8")
        code += blocks.OPTIONS+"\n".join(blocks.byte_chunk(i,v) for i,v in enumerate(chunks))+"\n"
        code += "\n".join(body for _,_,body in frame.stream_mapping(chunks,["a","b","c"],window=1,width=2))
        code += "\nrun_cmd ORProof.audit `mapping\n"
        status,_,log = kernel.audited_module(kernel.ROOT,code,["mapping"])
        self.assertEqual(status,"accepted",log[-1000:])
        before,sep,proposal = code.partition(":= streamProposal ")
        self.assertTrue(sep)
        for old,new in [("a AC 1","a AC 2"),("rhs AC 1","rhs AC 2")]:
            with self.subTest(change=old):
                self.assertEqual(proposal.count(old),1)
                status,_,log = kernel.audited_module(kernel.ROOT,before+sep+proposal.replace(old,new),["mapping"])
                self.assertNotEqual(status,"accepted")
                self.assertIn("error: application type mismatch\n  one rfl",log)
                self.assertIn("ORPROOF_FORBIDDEN sorryAx",log)

    def test_column_windows(self):
        # The missing price at index 2 is zero. Index 3 has a negative price.
        lib = frame.packed.LIB
        src = next(frame.packed.modules([],{},1))[2]
        for name in ("SparseFrame","SparseWindows"):
            src += (lib/(name+".lean")).read_text(encoding="utf8")
        src += """
open ORProof.Frame ORProof.Packed ORProof.SparseBytes
def chargesList : List Term := [.fee 2 1 4]
def decodedModel : Model := ⟨["a","b","c"],
  [[(0,0),(1,-1)],[],[(0,0),(2,-1)],[],[(0,0),(3,-1)],[]],
  [(0,0),(3,-2),(1,2)]⟩
"""
        with patch.object(frame,"COLUMN_BATCH",2):
            for i in (0,2):
                src += frame.column_checks(i,3,0)[1]
        names = ["prices3","domain3"]
        src += "".join(f"run_cmd ORProof.audit `{n}\n" for n in names)
        status,_,log = kernel.audited_module(kernel.ROOT,src,names)
        self.assertEqual(status,"accepted",log[-1000:])
        for old,new in [
            ("(3,-2),(1,2)","(3,-2),(2,1),(1,2)"),
            ("(3,-2),(1,2)","(1,2)"),
            ("(1,2)]","(1,2),(1,2)]"),
            ("(0,0),(3,-1)","(0,-1),(3,-1)"),
        ]:
            with self.subTest(change=new):
                self.assertEqual(src.count(old),1)
                status,_,log = kernel.audited_module(kernel.ROOT,src.replace(old,new),names)
                self.assertNotEqual(status,"accepted")
                self.assertIn("error: tactic 'decide'",log)

    def test_binary_bounds_and_mixed_rows(self):
        # BV alone supplies integrality and both bounds. There are no structural rows.
        box = (b"NAME bounds\nROWS\n N cost\nCOLUMNS\n a cost 1\nRHS\n"
               b"BOUNDS\n BV b a\nENDATA\n")
        mixed = MODEL.replace(b" L AB",b" E AB").replace(b" L AC",b" G AC")
        mixed = mixed.replace(b"cost -1",b"cost 1").replace(b" UP u a",b" LO u a 1\n UP u a")
        mixed = mixed.replace(b"rhs AC 1",b"rhs AC 1 cost -2")
        for raw,point,value,rows in [(box,b"=obj= 0\na 0\n",0,2),(mixed,b"=obj= 3\na 1\n",3,10)]:
            with self.subTest(value=value), TemporaryDirectory() as t:
                proof = json.loads(cert(raw))
                proof["triangles"] = []
                doc = frame.replay(raw,point,json.dumps(proof).encode(),Path(t)/"checked",
                                   mode="stream",jobs=2)
                self.assertEqual((doc["status"],doc["lower"],doc["upper"],doc["rows"]),
                                 ("kernel_optimal",value,value,rows))
        for bad in (b" BV b a 1",b" BV b a\n BV b a",b" BV b a\n UP b a 2",
                    b" LO b a 0\n BV b a",b" FX b a 1\n LO b a 0"):
            with self.subTest(bound=bad), self.assertRaisesRegex(ValueError,"bound"):
                blocks.matrix(box.replace(b" BV b a",bad))

    def test_prefix_scope(self):
        from tests.p7 import stream_prefix
        raw = MODEL+b"EXTRA\n"
        with TemporaryDirectory() as t:
            out = Path(t)
            doc = stream_prefix.replay(raw,10,out/"partial")
            self.assertEqual((doc["status"],doc["scope"],doc["original_model_kernel_proof"]),
                             ("kernel_prefix","mps_byte_prefix","open"))
            self.assertEqual(doc["prefix"],frame.packing.digest(b"\n".join(raw.split(b"\n")[:10])))
            self.assertEqual(doc["source"],frame.packing.digest(raw))
            self.assertNotIn("lower",doc)
            with self.assertRaisesRegex(ValueError,"proper prefix"):
                stream_prefix.replay(MODEL,MODEL.count(b"\n"),out/"whole")
            with self.assertRaisesRegex(ValueError,"proof failed at prefixFromBytes"):
                stream_prefix.replay(raw,MODEL.count(b"\n"),out/"closed")
            self.assertFalse((out/"closed/report.json").exists())

    def test_stream_boundaries(self):
        # Exercise the binary driver without Python normalization screening its input.
        raw = MODEL.rstrip()
        cases = [
            b"*" + b"a"*65537 + b"\n" + raw,
            raw.replace(b" a AC",b"\n"*503+b" a AC"),
            raw.replace(b" a AC 1",b"\n"*503+b" a AB 1"),
            raw.replace(b" c AC 1",b"\n"*499+b" a AC 1"),
            raw.replace(b" m 'MARKER' 'INTEND'",b"\n"*510),
            raw.replace(b" rhs AC",b"\n"*510+b" rhs BC"),
            raw.replace(b" UP u c",b"\n"*510+b" UP u b"),
            raw+b"\n"*515+b"EXTRA", b"*\x00\n"+raw, raw+b"\xff", raw[:-6],
        ]
        lib = frame.packed.LIB
        src = frame.packed.sparse_bytes.library()
        src += (lib/"SparseStream.lean").read_text(encoding="utf8")
        src += (lib/"SparseStreamIO.lean").read_text(encoding="utf8")
        src += """
def main (files : List String) : IO Unit := do
  for path in files do
    try
      let m ← parseStream path
      IO.println s!"{m.names.length},{m.rows.length}"
    catch _ => IO.println "rejected"
"""
        with TemporaryDirectory() as t:
            path = Path(t)/"Boundary.lean"
            path.write_bytes(src.encode())
            inputs = []
            for i,data in enumerate(cases):
                p = Path(t)/f"{i}.mps"
                p.write_bytes(data)
                inputs.append(str(p))
            run = kernel.lake(kernel.ROOT,"env","lean","-s65536","--run",str(path),*inputs)
        self.assertEqual(run.returncode,0,run.stdout[-1000:])
        self.assertEqual(run.stdout.strip().splitlines(),["3,9"]*2+["rejected"]*(len(cases)-2))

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
