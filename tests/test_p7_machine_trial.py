"""End-to-end kernel controls, including forged tables and execution events."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from formal import kernel
from orproof import packing
from tests.p7 import machine_trial as trial
from tests.p7.machine_controls import public_cases


class MachineTrial(TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name)
        _,self.raw,self.plan = next(public_cases())

    def test_same_program_across_sizes_and_fees(self):
        seen = {}
        for label,raw,plan in public_cases():
            name = label[:-1]
            self.assertEqual(seen.setdefault(name,plan["source"]),plan["source"])
            data,_,_,_,record = trial.execute(raw,plan["source"])
            self.assertEqual(len(data["a"]),data["m"]*data["n"])
            self.assertEqual(record["status"],"execution_checked")
            self.assertEqual(record["exit"]["checked_points"],0)
        self.assertEqual(len(seen),3)

    def test_tamper_cost_rhs_matrix_and_taken_branch(self):
        trial.build()
        data,spec,p,inst,r = trial.execute(self.raw,self.plan["source"])
        g = dict(model=packing.digest(self.raw),kind="optimal",value=2)
        for key in ("cost","b","a","branch"):
            with self.subTest(change=key):
                fake = deepcopy(r)
                if key=="branch":
                    event = next(e for e in fake["trace"] if e["op"]=="if")
                    event["taken"] = not event["taken"]
                _,_,code,names,_ = trial.linked_module(self.raw,g,self.plan,(data,spec,p,inst,fake))
                if key!="branch":
                    # Forge BOTH the decoded input and the emitted machine to avoid
                    # relying on the ordinary IR translation equality to catch it.
                    changed = deepcopy(data)
                    if key=="cost":
                        changed[key].reverse()
                    else:
                        changed[key][0] += 1
                    enc = trial.stack_machine.Encode.from_program(p,inst)
                    enc.inputs = {k:changed[k] for k in enc.inputs}
                    original = trial.stack_machine.Encode.from_program(p,inst).model()
                    import json
                    lit = lambda d: json.dumps(json.dumps(d))
                    self.assertIn(lit(data),code)
                    self.assertIn(original,code)
                    code = code.replace(lit(data),lit(changed)).replace(original,enc.model())
                status,_,log = kernel.audited_module(kernel.ROOT,code,names)
                self.assertNotEqual(status,"accepted")
                if key=="branch":
                    self.assertIn("ORPROOF_STACK_REJECTED",log)
                else:
                    line = code[:code.index("  decide +kernel\ntheorem certifiedResult")].count("\n")+1
                    self.assertIn(f"Replay.lean:{line}:",log,log[-600:])
                    self.assertIn("is false",log)

    def test_missing_lower_keeps_only_checked_upper(self):
        result = trial.audit(self.raw,dict(self.plan,witnesses={}),self.path/"partial")
        self.assertEqual((result["status"],result["upper"],result["lower"]),("open",2,None))
        self.assertEqual(result["optimal"]["missing"],["part0","part1","globalBound"])
        self.assertIn("certifiedResult",result["feasibility"]["axioms"])
        self.assertNotIn("globalBound",result["feasibility"]["axioms"])

    def test_cold_replay_and_tampering(self):
        folder = self.path/"first"
        report = trial.audit(self.raw,self.plan,folder)
        self.assertEqual(report["status"],"accepted")
        self.assertEqual((report["lower"],report["upper"]),(2,2))
        self.assertIn("certifiedResult",report["optimal"]["axioms"])
        self.assertIn("onlyRun",report["optimal"]["axioms"])
        self.assertEqual(report["family"],"open")
        with self.assertRaisesRegex(ValueError,"revision"):
            trial.cold(folder,self.path/"wrong","0"*64)
        cold = trial.cold(folder,self.path/"cold",report["request"])
        self.assertEqual(cold["artifacts"],report["artifacts"])
        (folder/"execution.json").write_bytes(b"{}")
        with self.assertRaisesRegex(ValueError,"different replay"):
            trial.cold(folder,self.path/"altered",report["request"])

    def test_unsupported_and_extra_fields(self):
        with self.assertRaisesRegex(ValueError,"binary"):
            trial.table(self.raw.replace(b"UP u x 1",b"UP u x 3"))
        report = trial.audit(self.raw,dict(self.plan,point=[0,1]),self.path/"extra")
        self.assertEqual(report["first_failure"],"submission")
        self.assertIsNone(report["upper"])
