"""Native state, discovery and exact bound rejection controls."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from formal import kernel
from tests.p7 import m412 as study
from tests.p7.m412_native import Native, execute, reference

lab, search = study.lab, study.search


class NativeTests(TestCase):
    @classmethod
    def setUpClass(cls):
        study.prior.m4_challenge.build()
        kernel.lake(kernel.ROOT,"build","ORProof.BranchBound").check_returncode()
        cls.model = study.prior.coupled(12)
        cls.native = Native(lab.SESSION.read_text())

    def test_resumption_and_receipt(self):
        run = execute(self.model,self.native)
        calls = reference(self.native,run)
        self.assertEqual(run["moves"],[1,2,3,4,0])
        self.assertLess(run["steps"],sum(len(c["record"]["trace"]) for c in calls))
        self.assertEqual(run["history"][-1]["cost"],99)
        run["moves"][1] = 3
        with self.assertRaisesRegex(ValueError,"disagree"):
            reference(self.native,run)

    def test_parallel_sessions_and_bad_frame(self):
        a,b = self.native.session(1),self.native.session(1)
        self.assertEqual(a.send(None),1)
        self.assertEqual(b.send(None),1)
        frame = dict(hits=[1],gaps=[2],costs=[1])
        self.assertEqual(a.send(frame),2)
        self.assertEqual(b.send(dict(frame,gaps=[0],hits=[0])),0)
        with self.assertRaisesRegex(ValueError,"continuation"):
            b.send(frame)
        with self.assertRaisesRegex(ValueError,"range"):
            a.send(dict(frame,gaps=[2**70]))
        with self.assertRaisesRegex(ValueError,"feedback"):
            a.send(dict(frame,hits=[]))
        self.assertEqual(a.send(dict(frame,gaps=[0],hits=[0])),0)

    def test_overflow_and_unsupported_reads(self):
        tree = dict(term=["*","g","g"])
        session = Native(search.compile_term(tree)[0]).session(1)
        session.send(None)
        with self.assertRaisesRegex(ValueError,"native exit -3"):
            session.send(dict(hits=[1],gaps=[2**40],costs=[1]))
        with self.assertRaisesRegex(ValueError,"dependency"):
            Native(lab.SESSION.read_text().replace("state best = 0","state best = n"))

    def test_generated_lemma_and_false_premise(self):
        tree = dict(term=["+","g",["*","g","h"]])
        native = Native(search.compile_term(tree)[0])
        run = execute(self.model,native)
        calls = reference(native,run)
        for used in (None,[]):
            source,names = lab.generate(self.model,1,tree,run["history"],calls,used=used)
            status,_,log = kernel.audited_module(kernel.ROOT,source,names)
            self.assertIn("zero_part1",names)
            if used is None:
                self.assertEqual(status,"accepted",log[:400])
            else:
                self.assertNotEqual(status,"accepted")
                self.assertIn("omega",log)

    def test_rounding_and_bad_bound(self):
        cert = study.bounds.dual(self.model)
        self.assertEqual(cert["bound"],99)
        code,_ = lab.feasibility(self.model,[9,15,9]+[0]*9)
        for delta in (0,1):
            proof = study.bounds.theorem("host0","lower",dict(cert,bound=99+delta))
            src = "import ORProof.SymbolicMap\n"+code+proof+"\nrun_cmd ORProof.audit `lower\n"
            status,_,log = kernel.audited_module(kernel.ROOT,src,["feasibleOnly","lower"])
            self.assertEqual(status=="accepted",delta==0,log[:400])
            if delta:
                self.assertIn("proved that the proposition",log)

    def test_injective_packing_and_mixed_rows(self):
        raw = b"""NAME set
ROWS
 N cost
 L first
 L second
COLUMNS
 M1 'MARKER' 'INTORG'
 x cost -1 first 1
 x second 1
 y cost -1 first 1
 y second 1
 M2 'MARKER' 'INTEND'
RHS
 rhs first 1 second 1
BOUNDS
 UP b x 1
 UP b y 1
ENDATA
"""
        with TemporaryDirectory() as d:
            row = study.bounds.incidence(raw,Path(d))
            self.assertEqual((row["status"],row["lower"]),("accepted",-1))
            with self.assertRaisesRegex(ValueError,"mixed"):
                study.bounds.incidence(raw.replace(b"L first",b"G first"),Path(d))
