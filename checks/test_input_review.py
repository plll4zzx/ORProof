"""Use the archived inputs and a temporary template. Never create a release."""
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from . import input_ledger, input_review
from .acceptance import candidate, decision, migration


class InputReview(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = candidate.EVIDENCE/"495e294"/"inputs.json"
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
