"""Use the archived inputs and a temporary template. Never create a release."""
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from . import audit_review, input_ledger, input_review, suite_review, transfer_review
from .acceptance import rebinding
from .acceptance import candidate, decision, migration


COMBINED = "c024c1e97e799d5076654c653e7ad0f67a172dceda610040eb8a2804b66e2452"
CONTROLS = {
    "S01": "98027a9af578ff7d131cafb28a1a08b63b395fdd16017540c2945dc4ae62da9f",
    "S02": "4008878ab880ceba815f29c41894d85268cbce10567b10b70390161d47e5f99f",
    "S04": "5ea43c7d7d46ba5238caf91ad6448df37a4e78a230a0b05ac7304d257fbf01ee",
    "S05": "cde5d2971fdb09c6a1528dc79b5e5ba956d11d715a81c0fcfc5279761fb51557",
    "S06": "5ae128a86839bebf4c524a01344b0b1a4f6703e3d5d2e5f6c3a80b02373bbac1",
    "S07": "da480b07333e3dae73e7ab766f652ebba2bd7451c403484e145fe610c1e2c987",
    "S08": "ec8a0cd4312109f494ac12e213d363551329beac6c1580cc1c883cb2512d1f31",
    "S12": "4546034392e2d62234aa10ca35a704284db7caefc18558228bed3782cd85363d",
    "S18": "da0728c9d820c430f7aff4ea0fa07372a3d3fa4965df8406e7786ff3fe80a781",
    "S21": "4ed62eee08de9da07911b1e51062207656b3474c90787b611b1034e5e4880343",
    "S24": "7a6d85a4d11e743fa0d20185f83491c2b8000811c99492f7beddad68a37699b8",
    "S34": "3127043d6cf4022f5e8425395b816a5e1999691ada1b29a2cf96c6f290e8b504"
}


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

    def test_suite_controls_require_matching_merged_receipt(self):
        base = candidate.EVIDENCE/"bcee359"
        path = base/"inputs.json"
        pin = "6afd783f53d3381566d9546fc87b88c9230e54dfa5b98ce2ead1549ee86e528a"
        audit = (base/"audit.json","58834b8a1fce1aba485a732193a3ccd17b99263ef5348095ba589fbd7bfb900a")
        sheet = deepcopy(self.sheet)
        sheet["binding"].update(commit=migration.CLIENT_FIX,version=decision._read(path,pin)["version"],
                                receipt=COMBINED)
        suite = [(k,base/(k+".json"),v) for k,v in CONTROLS.items()]
        result = input_ledger.populate(sheet,path,pin,base,audit=audit,suite=suite)
        self.assertEqual({k for k,v in result["items"].items() if v["status"]=="PASSED"},
                         {"S01","S02","S04","S05","S06","S07","S08","S12","S13","S16",
                          "S18","S21","S24","S34","S35"})
        self.assertIsNone(result["binding"]["regression"])
        for duplicate in (suite[:1]*2,[("S08",suite[0][1],suite[0][2])]):
            with self.assertRaisesRegex(ValueError,"wrong suite"):
                input_ledger.populate(sheet,path,pin,base,suite=duplicate)
        sheet["binding"]["receipt"] = "0"*64
        with self.assertRaisesRegex(ValueError,"scope"):
            input_ledger.populate(sheet,path,pin,base,suite=suite)

    def test_early_controls_are_bound_to_the_task_replay(self):
        base = candidate.EVIDENCE/"bcee359"
        path = base/"inputs.json"
        pin = "6afd783f53d3381566d9546fc87b88c9230e54dfa5b98ce2ead1549ee86e528a"
        extra = (base/"transfer.json","485d3dcc4011d662d118f0019ad53f615fa7792163d1588c12af2c5188ca3ba4")
        sheet = deepcopy(self.sheet)
        sheet["binding"].update(commit=migration.CLIENT_FIX,version=decision._read(path,pin)["version"],
                                receipt=COMBINED,task_runs=rebinding.CLIENT_RUNS)
        result = input_ledger.populate(sheet,path,pin,base,transfer=extra)
        self.assertEqual({k for k,v in result["items"].items() if v["status"]=="PASSED"},
                         {"S03","S09","S10","S13","S16"})
        for k in ("S03","S09","S10"):
            self.assertEqual(result["items"][k]["observations"]["registered"]["actual"],'"passed"')
        for old in (rebinding.TASK_RUNS,None):
            scope = deepcopy(sheet)
            scope["binding"]["task_runs"] = old
            with self.assertRaisesRegex(ValueError,"binding"):
                input_ledger.populate(scope,path,pin,base,transfer=extra)
        for edit in (lambda r:r.update(commit=migration.TASK_FIX),
                     lambda r:r["observations"]["S03"]["result"]["positive"]["pack"].pop(),
                     lambda r:r["observations"]["S09"]["result"]["negative"].pop("identity"),
                     lambda r:r["observations"]["S10"]["result"]["independent"].update(other_cost=0),
                     lambda r:r["observations"]["S10"]["effects"].update(file_write_requests=1),
                     lambda r:r["additional"]["result"]["tests"].popitem()):
            trial = decision._read(*extra)
            edit(trial)
            with self.assertRaises(ValueError):
                transfer_review.verify(trial,sheet["binding"])

    def test_suite_tampering_is_rejected(self):
        base = candidate.EVIDENCE/"bcee359"
        tree = migration._read(migration.CLIENT_FIX)
        tests = json.loads(tree["checks/m1.json"])["safety"]
        edits = {
            "S01":[lambda r:r["result"]["positive"]["solution"].update(value=14),
                   lambda r:r["result"]["negative"].update(source_guard="accepted"),
                   lambda r:r["result"]["positive"]["declared"].remove("reviewBinding")],
            "S02":[lambda r:r["result"]["negative"].update(indirect=["accepted",[]]),
                   lambda r:r["result"]["negative"].update(missing=["accepted",[]]),
                   lambda r:r.update(toolchain="wrong")],
            "S04":[lambda r:r["result"]["negative"].update(second="second"),
                   lambda r:r["result"]["positive"]["reused"].append("first"),
                   lambda r:r["result"]["independent"].update(same_nodes=False)],
            "S05":[lambda r:r["result"]["negative"]["forged"].append("accepted"),
                   lambda r:r["result"]["negative"]["timeout"][3].append("first"),
                   lambda r:r["result"]["independent"].update(real_false_bound="accepted")],
            "S06":[lambda r:r["rows"]["AB"]["negative"].pop(),
                   lambda r:r["rows"]["BC"]["independent"]["rules"][1].pop()],
            "S07":[lambda r:r["result"]["positive"].update(fraction=[3,11]),
                   lambda r:r["result"]["negative"].update(rounded=["accepted",""]),
                   lambda r:r["result"]["independent"].update(rebound=[True,False])],
            "S08":[lambda r:r["rows"]["AB"]["positive"][1].update(feasible=True),
                   lambda r:r["rows"]["BC"].update(independent=0)],
            "S12":[lambda r:r["result"]["positive"].update(permission="approved"),
                   lambda r:r["result"]["negative"].pop("judge"),
                   lambda r:r["result"]["independent"].update(no_proof=False)],
            "S18":[lambda r:r["result"]["negative"].update(spawn="allowed"),
                   lambda r:r["result"]["positive"]["limits"].pop(),
                   lambda r:r["result"]["independent"].update(terminated=False),
                   lambda r:r["effects"].update(pipe_writers=0)],
            "S34":[lambda r:r["result"]["positive"].update(fixed="proved"),
                   lambda r:r.update(report_id=r["fixed_id"]),
                   lambda r:r["result"]["negative"].update(source="accepted")],
            "S21":[lambda r:r["rows"]["pack"]["denials"].update(expired="accepted"),
                   lambda r:r["rows"]["schedule"]["fields"].append("/extra"),
                   lambda r:r["effects"].update(writes=1)],
            "S24":[lambda r:r["semantics"]["cases"]["signal"].update(exposed=True),
                   lambda r:r["agent"]["leaks"].update(journal=True),
                   lambda r:r["tasks"]["cases"]["field"].update(report=True),
                   lambda r:r["agent"].update(recovered=False)]}
        self.assertEqual(set(edits),set(CONTROLS))
        self.assertEqual(set(suite_review.PROBES),set(CONTROLS))
        for key,pin in CONTROLS.items():
            original = decision._read(base/(key+".json"),pin)
            binding = dict(commit=migration.CLIENT_FIX,version=original["version"],receipt=COMBINED)
            for edit in edits[key]+[lambda r:r["tests"].popitem(),lambda r:r.update(checker="0"*64),
                                    lambda r:r.update(commit=migration.TASK_FIX)]:
                row = deepcopy(original)
                edit(row)
                with self.subTest(key=key), self.assertRaises(ValueError):
                    suite_review.verify(key,row,binding,tests[key])
