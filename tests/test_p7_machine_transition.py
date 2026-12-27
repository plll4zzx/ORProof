"""Independent expectations for a two-program exchange and negative paths."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from formal import kernel
from tests.p7 import machine_study as study, machine_transition as joint
from tests.p7.machine_controls import study_cases
from tests.p7.machine_marginal import split, trial
from tests.p7.machine_overlap import inputs
from tests.p7.machine_transition_controls import costly_center


class Transition(TestCase):
    def setUp(self):
        self.tmp = TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)

    def parent(self,raw,old):
        req = dict(model=trial.packing.digest(raw),contract="optimal",protocol=trial.protocol(),
                   submission=old,parent=None)
        trial.write(self.root/"input.mps",raw)
        trial.write(self.root/"request.json",trial.encoded(req))
        return trial.digest(req)

    def test_joint_obligations_and_withheld_branch(self):
        _,raw,old = next(t for t in inputs() if t[0]=="shared")
        expected = dict(mapping=[],columnMap=["mapping"],improvement=["mapping"],
                        restoration=["mapping"],candidate=["mapping"],part0Left=["mapping"],
                        part0Right=["mapping"],part0=["part0Left","part0Right"],
                        globalBound=["mapping","part0"],
                        resultFromBytes=["mapping","columnMap","improvement","restoration",
                                         "candidate","globalBound"])
        candidate = split()
        info,src,names,_ = joint.compose(raw,old,candidate)
        self.assertEqual({g["name"]:g["depends"] for g in info["obligations"]},expected)
        self.assertEqual(info["exchange"],dict(old=[0,1,1,1],local=[1,0,0,0],free=[0,1,2,3],before=3))
        self.assertEqual(info["goal"]["value"],2)
        self.assertIn("Earlier.controlCovered",src)
        self.assertIn("certifiedTransition",names)
        pin = self.parent(raw,old)
        for name in ("part0Left","part0Right","globalBound"):
            missing = deepcopy(candidate)
            del missing["witnesses"][name]
            folder = self.root/name
            r = joint.audit(self.root,pin,missing,folder)
            self.assertEqual((r["missing"],r["upper"],r["lower"]),([name],None,None))
            self.assertFalse((folder/"Generated.lean").exists())
            self.assertEqual(joint.cold(folder,r["request"],folder.with_suffix(".cold"))["status"],"open")

    def test_reject_stale_input_manual_point_and_edited_traces(self):
        _,raw,old = next(t for t in inputs() if t[0]=="shared")
        pin = self.parent(raw,old)
        with self.assertRaisesRegex(ValueError,"revision"):
            joint.audit(self.root,"0"*64,split(),self.root/"stale")
        for name,value in (("point",[1,0,0,0]),("exchange",{}),("value",2)):
            r = joint.audit(self.root,pin,dict(split(),**{name:value}),self.root/name)
            self.assertEqual((r["first_failure"],r["lower"],r["upper"]),("proposal",None,None))
        missing = split()
        del missing["witnesses"]["part0Left"]
        first = self.root/"open"
        report = joint.audit(self.root,pin,missing,first)
        (first/"prior.json").write_bytes((first/"current.json").read_bytes())
        with self.assertRaisesRegex(ValueError,"different transition evidence"):
            joint.cold(first,report["request"],self.root/"altered")
        (self.root/"input.mps").write_bytes(costly_center()[0])
        with self.assertRaisesRegex(ValueError,"parent model"):
            joint.audit(self.root,pin,split(),self.root/"replacement")

    def test_kernel_rejects_forged_earlier_result(self):
        _,raw,proposal = next(t for t in study_cases() if t[0]=="choose2")
        pin = self.parent(raw,study.first_failure("choose2",proposal,"algorithm"))
        folder = self.root/"first"
        r = joint.audit(self.root,pin,proposal,folder)
        self.assertEqual((r["status"],r["lower"],r["upper"]),("accepted",1,1))
        self.assertEqual(r["exchange"],dict(old=[1,0,0],free=[0,2],local=[0,1],before=4))
        names = list(r["axioms"])
        self.assertTrue({"Earlier.completeRun","Earlier.controlCovered","priorInput",
                         "completeRun","controlCovered","certifiedTransition"}<=set(names))
        good = joint.cold(folder,r["request"],self.root/"cold")
        self.assertEqual(good["source"],r["source"])
        src = (folder/"Generated.lean").read_text(encoding="utf8")
        self.assertEqual(src.count("Earlier.observed [1, 0, 0]"),1)
        forged = src.replace("Earlier.observed [1, 0, 0]","Earlier.observed [0, 0, 1]")
        status,_,log = kernel.audited_module(kernel.ROOT,forged,names)
        self.assertNotEqual(status,"accepted")
        self.assertIn("type mismatch",log)
        self.assertIn("Earlier.answerBound",log)
