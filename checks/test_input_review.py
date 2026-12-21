"""Use the archived inputs and a temporary template. Never create a release."""
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from . import audit_review, input_ledger, input_review
from .acceptance import candidate, decision, migration


class InputReview(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = candidate.EVIDENCE/"495e294"/"inputs.json"
        cls.audit = cls.record.with_name("audit.json")
        cls.audit_pin = "43d0bdb352807f1261d7be3a539c62a92aed1c16e3ff32552b7aae762c66e053"
        cls.pin = "6627e7aa65fde17eb6990fabbf8384eb620da525dc27944e6b875ee0524982e5"
        cls.data = decision._read(cls.record,cls.pin)
        cls._tree = migration._read(migration.TASK_FIX)
        cls.registry = json.loads(cls._tree["checks/m1.json"])
        cls.names = {k:cls.registry["safety"][k] for k in ("S13","S16")}
        # Shape fixture only. No live combined run or regression is asserted here.
        source = dict(commit=migration.TASK_FIX, version=cls.data["version"], receipt="fixture",
                      regression=None, layers=cls.registry["layers"], safety={
                          "S%02d"%i:dict(stage="M1") for i in range(1,36)},
                      requirements=dict.fromkeys(json.loads(cls._tree["checks/requirements.lock.json"]),{}),
                      packages=json.loads(cls._tree["checks/packages.json"]),
                      deliverables=["fixture"]*4)
        cls.sheet = decision.template(source)

    def test_audit_reconstructs_external_checkpoint_and_retains_failure(self):
        result = input_ledger.populate(self.sheet,self.record,self.pin,self.record.parent,
                                       audit=(self.audit,self.audit_pin))
        self.assertEqual({k for k,r in result["items"].items() if r["status"]!="PENDING"},
                         {"S13","S16","S35"})
        observed = result["items"]["S35"]["observations"]
        self.assertEqual(json.loads(observed["positive"]["actual"])["outcome"],"aborted")
        self.assertEqual(observed["effects"]["writes"],"0")
        self.assertEqual(observed["effects"]["external_calls"],"0")
        self.assertIsNone(result["binding"]["regression"])
        with self.assertRaisesRegex(ValueError,"changed evidence"):
            input_ledger.populate(self.sheet,self.record,self.pin,self.record.parent,
                                  audit=(self.audit,"0"*64))

    def test_client_review_rejects_mixed_archives(self):
        path = candidate.EVIDENCE/"bcee359"/"inputs.json"
        pin = "6afd783f53d3381566d9546fc87b88c9230e54dfa5b98ce2ead1549ee86e528a"
        audit = (path.with_name("audit.json"),"58834b8a1fce1aba485a732193a3ccd17b99263ef5348095ba589fbd7bfb900a")
        data = decision._read(path,pin)
        sheet = deepcopy(self.sheet)
        sheet["binding"].update(commit=migration.CLIENT_FIX,version=data["version"])
        result = input_ledger.populate(sheet,path,pin,path.parent,audit=audit)
        changed = {k for k,v in result["items"].items() if v!=sheet["items"][k]}
        self.assertEqual(changed,{"S13","S16","S35"})
        for key in changed:
            row = result["items"][key]
            self.assertEqual(row["status"],"PASSED")
            self.assertTrue(all(o["command"].endswith(" --client-repair")
                                for o in row["observations"].values()))
        base = path.parent.parent
        for target,record,anchor,trial in (
                (sheet,self.record,self.pin,audit),
                (self.sheet,path,pin,(self.audit,self.audit_pin)),
                (sheet,path,pin,(self.audit,self.audit_pin)),
                (self.sheet,self.record,self.pin,audit)):
            with self.assertRaises(ValueError):
                input_ledger.populate(target,record,anchor,base,audit=trial)
        with TemporaryDirectory() as tmp:
            base = Path(tmp)
            for key,value in (("checker",self.data["checker"]),("command",self.data["command"])):
                raw = json.dumps({**data,key:value}).encode()
                record = base/"record.json"
                record.write_bytes(raw)
                with self.assertRaisesRegex(ValueError,"scope"):
                    input_ledger.populate(sheet,record,decision.digest(raw),base)

    def test_audit_rejects_tampering_and_unaccounted_side_effects(self):
        original = decision._read(self.audit,self.audit_pin)
        for field, change in (
                ("runner",lambda r:r.update(actor="0"*64)),
                ("failure",lambda r:r["journal"].pop(-2)),
                ("reported result",lambda r:r["report"].update(status="passed")),
                ("head",lambda r:r["anchors"].update(head="0"*64)),
                ("missing negative",lambda r:r["replay"]["rejected"].pop()),
                ("replay write",lambda r:r["reader"]["effects"].update(file_write_requests=1)),
                ("unknown call",lambda r:r["writer"]["effects"].update(external_calls=3)),
                ("wrong command",lambda r:r["writer"].update(runtime_queries=["other","other"])),
                ("modified outputs",lambda r:r.update(unchanged=False))):
            with self.subTest(field=field), self.assertRaises(ValueError):
                record = deepcopy(original)
                change(record)
                audit_review.verify(record,self.data["version"],self.registry["safety"]["S35"])

    def test_command_text_alone_is_not_runtime_provenance(self):
        watch = audit_review.RuntimeCalls()
        watch("subprocess.Popen",(None,'C:\\WINDOWS\\System32\\cmd.exe /c "ver"',None,None))
        self.assertEqual(watch.queries,[])

    def test_archive_populates_only_input_controls(self):
        sheet = input_ledger.populate(self.sheet,self.record,self.pin,self.record.parent)
        changed = {k for k,row in sheet["items"].items() if row!=self.sheet["items"][k]}
        self.assertEqual(changed,{"S13","S16"})
        for key in changed:
            self.assertEqual(sheet["items"][key]["status"],"PASSED")
            obs = sheet["items"][key]["observations"]
            self.assertTrue(all(r["actual"]==r["expected"] for r in obs.values()))
        with self.assertRaisesRegex(ValueError,"empty review"):
            input_ledger.populate(sheet,self.record,self.pin,self.record.parent)

    def test_versions_pins_and_missing_scenarios(self):
        altered = deepcopy(self.sheet)
        altered["binding"]["commit"] = migration.REPAIRED
        with self.assertRaisesRegex(ValueError,"template"):
            input_ledger.populate(altered,self.record,self.pin,self.record.parent)
        with self.assertRaisesRegex(ValueError,"changed evidence"):
            input_ledger.populate(self.sheet,self.record,"0"*64,self.record.parent)
        altered = deepcopy(self.sheet)
        altered["items"]["regression"] = altered["items"].pop("S24")
        with self.assertRaisesRegex(ValueError,"inventory"):
            input_ledger.populate(altered,self.record,self.pin,self.record.parent)
        with TemporaryDirectory() as tmp:
            base = Path(tmp)
            path = base/"record.json"
            data = deepcopy(self.data)
            del data["rows"]["S16"]["stream"]
            raw = json.dumps(data).encode()
            path.write_bytes(raw)
            with self.assertRaisesRegex(ValueError,"missing case"):
                input_ledger.populate(self.sheet,path,decision.digest(raw),base)
            with self.assertRaises(ValueError):
                input_ledger.populate(self.sheet,self.record,self.pin,base)

    def test_skips_effects_and_wrong_diagnostics(self):
        for key, group in self.names.items():
            data = deepcopy(self.data)
            data["suite"]["tests"][group[0]]="skipped"
            self.assertEqual(input_review.status(data,key,self.names),"FAILED")
            for label, row in self.data["rows"][key].items():
                for field in row["effects"]:
                    changed = deepcopy(self.data)
                    changed["rows"][key][label]["effects"][field] = 1
                    self.assertEqual(input_review.status(changed,key,self.names),"FAILED")
                for field in row["actual"]:
                    changed = deepcopy(self.data)
                    changed["rows"][key][label]["actual"][field] = None
                    self.assertEqual(input_review.status(changed,key,self.names),"FAILED")
