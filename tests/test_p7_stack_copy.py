"""Whole-vector events, binary slice evidence and public comparison controls."""
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from archive import history
from checks import freeze
from core.math import Diagnostic
from formal import kernel, stack_machine as stack
from tests.p7 import binary_slice as sliced, machine_trial as trial, machine_panel as panel
from tests.p7.machine_panel_review import review
from tests.p7.machine_controls import selection

SWAP = """program v1
algorithm Swap() implements host
  state u = fill(n, 0)
  state v = fill(n, 0)
  update u[2] = 1
  update u = v, v = u
  update u[2] = 0
  return x = v
"""


class Migration(TestCase):
    def test_ungraded_pair_and_changed_submission(self):
        with TemporaryDirectory() as tmp:
            base = Path(tmp)
            folder = base/"trial"
            folder.mkdir()
            arms = ("single","paired")
            raw,_ = selection([4,3,1])
            (folder/"sample.mps").write_bytes(raw)
            doc = dict(schema="public-repair-pair-1",protocol=trial.protocol(),
                       prompts={a:trial.packing.digest(a.encode()) for a in arms},
                       models=dict(sample=trial.packing.digest(raw)),scope="public_exploratory",
                       resource_usage="not_attested",isolation="context_only")
            pin = trial.digest(doc)
            trial.write(folder/"plan.json",trial.encoded(doc))
            pins = []
            for arm in arms:
                (folder/(arm+".txt")).write_bytes(arm.encode())
                entry = dict(source=SWAP.replace("v = u","u[1] = 0"),rationale=arm)
                trial.write(folder/(arm+".json"),trial.encoded(entry))
                receipt = dict(plan=pin,prompt=doc["prompts"][arm],response=trial.digest(entry),
                               elapsed=1,agent=arm)
                trial.write(folder/(arm+"-receipt.json"),trial.encoded(receipt))
                pins.append(trial.digest(panel.run(folder,pin,arm,base/arm)))
            self.assertEqual(review(base,pin,*pins,base/"review")["comparable"],0)
            with self.assertRaisesRegex(ValueError,"digest mismatch"):
                review(base,pin,*reversed(pins),base/"wrong-arm")
            (folder/"single.json").write_bytes(b"{}")
            with self.assertRaisesRegex(ValueError,"digest mismatch"):
                review(base,pin,*pins,base/"wrong-program")

    def test_semantic_delta(self):
        old = json.loads((freeze.ROOT/"tests/p7/p7-stack-copy.lock.json").read_bytes())
        new = json.loads((freeze.ROOT/freeze.LOCK).read_bytes())
        row = history.SEMANTIC["stack-copy"]
        self.assertEqual(row["before"],old["id"])
        self.assertEqual(freeze._stamp(old["files"]),old["id"])
        self.assertEqual(set(row["delta"]),{"archive/registry.json","archive/history.py",
                                           "formal/stack_machine.py","formal/ORProof/StackMachine.lean"})
        self.assertEqual(history.engineering_inventory(new["files"],"stack-copy"),old["files"])
        with self.assertRaises(ValueError):
            freeze.verify(expect=old["id"])
        for k in row["delta"]:
            with self.assertRaises(ValueError):
                history.engineering_inventory({**new["files"],k:"0"*64},"stack-copy")

    def test_pair(self):
        left,right = (dict(state="feasible",cost=z) for z in (1,2))
        bad = dict(state="conflict")
        self.assertEqual(panel.compare(left,right),dict(change="more_expensive",cost_delta=1))
        self.assertEqual(panel.compare(right,left)["change"],"cheaper")
        self.assertEqual(panel.compare(right,right)["change"],"tie")
        self.assertEqual(panel.compare(bad,left)["change"],"repair")
        self.assertEqual(panel.compare(left,bad)["change"],"regression")
        self.assertEqual(panel.compare(left,dict(state="unknown"))["change"],"unpaired")
        self.assertEqual(panel.evidence(dict(status="open",upper=0))["state"],"unknown")


class CopyAndSlice(TestCase):
    @classmethod
    def setUpClass(cls):
        trial.build()

    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.raw,self.sub = selection([4,3,1])
        self.sub["source"] = SWAP

    def test_commit(self):
        src = (trial.ROOT/"library/p7/StackCopy.lean").read_text()
        names = ["ORProof.StackMachine."+name for name in ("commitVector","commitOther")]
        src += "".join("\nrun_cmd ORProof.audit `"+name+"\n" for name in names)
        status,_,log = kernel.audited_module(kernel.ROOT,src,names)
        self.assertEqual(status,"accepted",log[-500:])

    def test_simultaneous(self):
        init = self.root/"initial"
        a = trial.audit(self.raw,self.sub,init)
        b = trial.cold(init,self.root/"cold",a["request"])
        self.assertEqual((b["status"],b["upper"],b["lower"]),("accepted",1,1),b.get("reason"))
        data,_,program,instance,record = trial.execute(self.raw,SWAP)
        enc = stack.Encode.from_program(program,instance)
        original = enc.report(record)
        self.assertEqual(original["account"]["total"]["writes"],14)
        for field in ("payload","writes"):
            report = deepcopy(original)
            if field=="payload":
                event = next(e for e in report["events"] if len(e["writes"])==2)
                event["writes"][0][1][1][2] = 1
            else:
                report["account"]["total"]["writes"] -= 1
            src,names = stack.generate(enc.model(),enc.keys(),json.dumps(data),report,[[0,0,1]])
            status,_,log = kernel.audited_module(kernel.ROOT,src,names)
            self.assertNotEqual(status,"accepted")
            self.assertIn("ORPROOF_STACK_REJECTED",log,log[-500:])

    def test_diagnostic(self):
        bad = SWAP.replace("update u = v, v = u","update u[0] = cost[0]")
        r = trial.audit(self.raw,dict(self.sub,source=bad),self.root/"bad")
        self.assertEqual(r["diagnostic"]["source"],dict(line=6,column=3))
        self.assertIn("Nat",r["diagnostic"]["rule"])
        self.assertEqual(r["diagnostic"]["statement"],"update u[0] = cost[0]")
        with self.assertRaisesRegex(Diagnostic,"E_ALIAS"):
            trial.execute(self.raw,SWAP.replace("v = u","u[1] = 0"))

    def test_singleton(self):
        raw,_ = selection([1])
        data,_,program,instance,record = trial.execute(raw,SWAP.replace("u[2]","u[0]"))
        enc = stack.Encode.from_program(program,instance)
        report = enc.report(record)
        event = next(e for e in report["events"] if len(e["writes"])==2)
        self.assertEqual(event["writes"][1][1],[None,[1]])
        for value in ([1],1):
            event["writes"][1][1][1] = value
            src,names = stack.generate(enc.model(),enc.keys(),json.dumps(data),report,[[1]])
            status,_,log = kernel.audited_module(kernel.ROOT,src,names)
            if isinstance(value,list):
                self.assertEqual(status,"accepted",log[-500:])
            else:
                self.assertNotEqual(status,"accepted")
                self.assertIn("ORPROOF_STACK_REJECTED",log,log[-500:])

    def test_binary(self):
        point = b"=obj= 4\nv0 1\n"
        for free in ([1,1],[3],[True],[],[-1]):
            with self.assertRaises(ValueError):
                sliced.project(self.raw,point,free)
        init = self.root/"initial"
        with patch.object(sliced,"propose",return_value=dict(point=[0,0,1],value=1)):
            a = sliced.audit(self.raw,point,[0,1,2],init)
        b = sliced.cold(self.raw,point,init,a["request"],self.root/"cold")
        self.assertEqual((b["local_minimum"],b["domain_size"],b["global_bound"]),(1,8,None))
        data = sliced.project(self.raw,point,[0,1,2])
        data["rows"].reverse()
        self.assertEqual(sliced.slice_id(data),b["slice_id"])
        with self.assertRaisesRegex(ValueError,"different projected problem"):
            sliced.audit(self.raw,point,[2,1,0],self.root/"changed",expect_slice=b["slice_id"])
        with self.assertRaises(ValueError):
            sliced.cold(self.raw,point+b"\n",init,a["request"],self.root/"stale")
        req = json.loads((init/"request.json").read_bytes())
        with self.assertRaises(ValueError):
            sliced.audit(self.raw,point,[2,1,0],self.root/"order",replay=req)
        for i,wrong in enumerate((dict(point=[0,0,1],value=0),dict(point=[1,0,0],value=4))):
            with patch.object(sliced,"propose",return_value=wrong):
                rejected = sliced.audit(self.raw,point,[0,1,2],self.root/str(i))
            self.assertNotEqual(rejected["status"],"accepted")
            self.assertIsNone(rejected["local_minimum"])
            self.assertIn("is false",(self.root/str(i)/"audit.log").read_text())
