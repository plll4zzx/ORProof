"""Check field spelling against the same lex and prefix statements as raw chunks."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from formal import kernel
from orproof import blocks, packed, packing, sparse_bytes
from tests.p7 import frame_profile, record_bytes, stream_prefix
from tests.test_p7_packing import MODEL


class RecordBytes(TestCase):
    def test_exact_spelling(self):
        for n in range(6):
            for tail in product(b' *a"\\', repeat=n):
                line = b" " + bytes(tail)
                fields = record_bytes.fields(line)
                rebuilt = b"".join(b" "*(k+1)+w.encode("ascii") for k,w in fields)
                self.assertEqual(line, rebuilt)
                self.assertEqual(line.decode().split(), [w for _,w in fields if w])
        self.assertEqual(record_bytes.fields(b""), [])

    def test_dispatch_and_unchanged_default(self):
        for chunk in (b"ROWS", b"* comment", b" x\r\n y", b" x\t2", b" \x7f", b" \x80",
                      b" "*(record_bytes.MAX_BYTES+1)):
            self.assertFalse(record_bytes.eligible(chunk))
            with self.assertRaises(ValueError):
                record_bytes.declaration(0, chunk)
        prefix = b"* comment\r\n x 2\n\n  \n *"
        chunks = stream_prefix.partition(prefix, 1)
        self.assertEqual(b"\n".join(chunks), prefix)
        legacy = stream_prefix.plan(prefix, split=1)[1][0]
        self.assertEqual(legacy[2], blocks.OPTIONS+"\n".join(
            blocks.byte_chunk(i,c) for i,c in enumerate(chunks)))
        mixed = stream_prefix.plan(prefix, split=1, records=True)[1][0]
        self.assertIn(blocks.byte_chunk(0,chunks[0]), mixed[2])
        self.assertEqual(mixed[1], ["scan0","boundBytes1","scan1"])

    def test_mixed_column_proof(self):
        # Cut inside the first column, after its first pair of coefficients.
        with TemporaryDirectory() as tmp:
            doc = stream_prefix.replay(MODEL,None,Path(tmp)/"proof",columns=2,
                                       split=9,width=1,records=True)
        self.assertEqual(doc["record_encoding"]["fallback_indices"], [0])
        self.assertEqual(doc["record_encoding"]["encoded"], 1)
        self.assertEqual(doc["status"], "kernel_columns")
        self.assertEqual(doc["original_model_kernel_proof"], "open")
        self.assertEqual(doc["prefix"], packing.digest(b"\n".join(MODEL.split(b"\n")[:13])))
        self.assertEqual(doc["observation"], stream_prefix.columns_before_change(MODEL,2))
        self.assertEqual(doc["modules"][-1]["declarations"][-1], "columnsFromBytes")
        for node in doc["modules"]:
            for axioms in node["axioms"].values():
                self.assertLessEqual(set(axioms), {"propext","Quot.sound"})

    def test_serial_comparison(self):
        raw = b"ROWS\n" + b" L ab\n"*128 + b" x ab 1\n"*128
        waves, samples = frame_profile.record_controls(raw,[2,130])
        self.assertEqual([w[0][0] for w in waves], ["library","legacy","records","records","legacy"])
        self.assertEqual([s["sha256"] for s in samples],
                         [packing.digest(b"\n".join([row]*128)) for row in (b" L ab",b" x ab 1")])
        for (node,) in waves[1:]:
            self.assertEqual(len(node[1]),8)
            self.assertEqual(node[3],[waves[0][0][1][-1]])
        for starts in ([],[0],[1],[131]):
            with self.assertRaises(ValueError):
                frame_profile.record_controls(raw,starts)

    def test_kernel_checks_proposed_fields(self):
        kernel.build(kernel.ROOT)
        built = kernel.lake(kernel.ROOT,"build","ORProof.Mps")
        self.assertEqual(built.returncode,0,built.stdout[-1000:])
        lib = sparse_bytes.library()
        for name in ("SparseBlocks.lean","SparseRecords.lean"):
            lib += (packed.LIB/name).read_text(encoding="utf8")
        code = record_bytes.declaration(0,b'   x  row 1  \n * "\\\n\n  \n y a 2\n')
        names = ["boundBytes0","scan0"]
        def audit(proposal):
            source = lib+"\nopen ORProof.SparseBytes\n"+proposal+"\n"
            source += "".join(f"run_cmd ORProof.audit `{n}\n" for n in names)
            return kernel.audited_module(kernel.ROOT,source,names)
        status,_,log = audit(code)
        self.assertEqual(status,"accepted",log[-1000:])
        # Alter both spellings so byte equality still holds. A space inside
        # one proposed word must be rejected by the lexical precondition.
        forged = code.replace('"row"','"r w"').replace("  row 1","  r w 1")
        status,_,log = audit(forged)
        self.assertNotEqual(status,"accepted")
        self.assertIn("error: tactic 'decide'",log)
        for old,new in [('(2,"x")','(1,"x")'), ('(1,"row")','(1,"bad")'),
                        ('(0,"1")','(0,"2")'), ('(1,"")','(0,"")'),
                        ('(2,"x"),(1,"row")','(1,"row"),(2,"x")')]:
            with self.subTest(change=old):
                self.assertIn(old,code)
                status,_,log = audit(code.replace(old,new,1))
                self.assertNotEqual(status,"accepted")
                self.assertIn("error: tactic 'decide'", log)
