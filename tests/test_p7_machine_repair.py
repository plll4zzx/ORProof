"""Negative and replay controls for the joint repair path and row diagnostic."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from formal import kernel
from tests.p7 import machine_capacity, machine_repair as repair, machine_trial as trial
from tests.p7 import machine_transition, sparse_repair as sparse
from tests.p7.machine_controls import study_cases


class Repair(TestCase):
    def setUp(self):
        _,self.raw,self.old = next(x for x in machine_capacity.faults() if x[0]=="excess")
        self.new = next(ref for k,_,ref in study_cases() if k=="choose2")
        self.short = dict(self.new,witnesses={})
        d = TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.root = Path(d.name)
        self.req = dict(model=trial.packing.digest(self.raw),protocol=trial.protocol(),
                        submission=self.old,contract="optimal",parent=None)
        self.pin = trial.digest(self.req)
        trial.write(self.root/"request.json",trial.encoded(self.req))
        trial.write(self.root/"input.mps",self.raw)

    def test_contracts_are_distinct(self):
        with self.assertRaisesRegex(ValueError,"two feasible"):
            machine_transition.compose(self.raw,self.old,self.new)
        for before,after,goal in ((self.new,self.new,"optimal"),(self.old,self.old,"upper"),
                                  (self.old,self.new,"upper"),(self.old,self.new,"lower"),
                                  (self.old,dict(self.new,point=[0,0,1]),"optimal")):
            with self.assertRaises(ValueError):
                repair.compose(self.raw,before,after,goal)
        result,code,_,_,_ = repair.compose(self.raw,self.old,self.short,"optimal")
        self.assertEqual(result["missing"],["globalBound"])
        self.assertIsNone(code)

    def test_kernel_rejects_wrong_row(self):
        _,code,names,_,_ = repair.compose(self.raw,self.old,self.new,"optimal")
        token = "def offending : Witness := "
        self.assertEqual(code.count(token),1)
        before,rest = code.split(token)
        forged = before+token+'⟨0,"other","E+",2⟩\n'+rest.split("\n",1)[1]
        trial.build()
        status,_,log = kernel.audited_module(kernel.ROOT,forged,names)
        self.assertNotEqual(status,"accepted")
        self.assertIn("is false",log)
        self.assertIn("check bytesIn inputModel [1, 1, 1] offending = true",log)
        self.assertIn("ORPROOF_FORBIDDEN sorryAx",log)

    def test_no_borrowed_bound_and_no_stale_inputs(self):
        path = self.root/"initial"
        r = repair.audit(self.root,self.pin,self.short,"upper",path)
        self.assertEqual((r["status"],r["lower"],r["upper"]),("accepted",None,1))
        self.assertEqual(r["violation"],dict(name="pick",index=0,side="E+",residual=2))
        self.assertIn("certifiedRepair",r["axioms"])
        with self.assertRaisesRegex(ValueError,"revision"):
            repair.cold(path,self.pin,self.root/"different")
        (path/"prior"/"input.mps").write_bytes(self.raw.replace(b"fee 4",b"fee 2"))
        with self.assertRaisesRegex(ValueError,"parent model"):
            repair.cold(path,r["request"],self.root/"stale")

    def test_expanded_direction_and_sparse_headers(self):
        empty = b"=obj= 0\n"
        valid = b"\n=obj= 1.0000\nv2 1\n"
        record = sparse.project(self.raw,empty,valid,1)
        self.assertEqual(record["terms"][1],dict(name="v2",j=3,a=-1,old=0,new=1))
        self.assertEqual(record["terms"][0]["a"],1)
        for value in (-1,True,record["rows"]):
            with self.assertRaises(ValueError):
                sparse.project(self.raw,empty,valid,value)
        for point in (b"missing\n",valid+b"z 1\n",valid+b"v2 1\n"):
            with self.assertRaises(ValueError):
                sparse.project(self.raw,empty,point,1)
        with self.assertRaisesRegex(ValueError,"different inputs"):
            sparse.run(self.raw,empty,valid,0,self.root/"other",self.pin)

    def test_failed_row_must_be_cleared(self):
        empty = b"=obj= 0\n"
        kernel.build(kernel.ROOT)
        result = sparse.run(self.raw,empty,empty,1,self.root/"conflict")
        self.assertNotIn("display",result)
        self.assertNotEqual(result["status"],"accepted")
        self.assertIn("is false",(self.root/"conflict"/"audit.log").read_text(encoding="utf8"))
