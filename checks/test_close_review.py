"""The supplemental M1 ledger must preserve scope, omissions and negative results."""
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from . import bound_review as bound, close_review as close, criteria_review
from .acceptance import decision


class CloseReview(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.records = {}
        cls.registry = {}
        for name, spec, pin, _ in close.STAGES:
            raw = (close.BASE/("full-"+name+".observations.json")).read_bytes().replace(b"\r\n",b"\n")
            assert decision.digest(raw)==pin
            record = cls.records[name] = json.loads(raw)
            for key,group in record["registered"]["groups"].items():
                cls.registry[key] = dict(tests=group)
        mixed = json.loads((close.BASE/"transfer-tests.json").read_bytes())
        cls.registry["R34"] = dict(tests=mixed["groups"]["R34"])

    def test_recompute_registered_results(self):
        for name,spec,_,_ in close.STAGES:
            record = self.records[name]
            report = dict(binding=record["binding"],review_sha256=record["prior"],
                          criteria=dict(requirements=self.registry,packages={}))
            self.assertEqual(set(criteria_review.verify(spec,record,report)),set(spec.ITEMS))
            for field in ("prior","source","results"):
                with self.assertRaises(ValueError):
                    criteria_review.verify(spec,dict(record,**{field:"changed"}),report)

    def test_changed_input_retry_impact_and_claim(self):
        for name,spec,_,_ in close.STAGES:
            changes = dict(events=[(("restart",),False),(("prefix",),"bad"),
                                   (("report","results",11,"state","completed",0,0),2),
                                   (("forged",1),[]),(("task","demand",0),1),
                                   (("report","proof","axioms","traceSafety"),["sorryAx"])],
                           library=[(("model",0),"foreign"),(("refused",1),"proved"),
                                    (("entries","historical_routes@1"),"requires_replay"),
                                    (("dependency","joined","requires"),["left"]),
                                    (("lost","retained"),[]),(("executions",0,1),[0]*4)])
            for path,value in changes[name]:
                data = deepcopy(self.records[name]["facts"])
                obj = data
                for k in path[:-1]:
                    obj = obj[k]
                obj[path[-1]] = value
                with self.subTest(path=path), self.assertRaises(ValueError):
                    spec.assess(data)

    def test_failure_cannot_be_overwritten_or_discarded(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            bound.unpack((bound.BASE/"review.zip").read_bytes(),root)
            sheet = decision._read(root/"full-protocol.json",bound.FINAL)
            report = dict(binding=sheet["binding"],criteria=dict(requirements=self.registry),
                          items=dict(R34=dict(kind="requirement",mandatory=True)))
            updated = close.failure(root,report,sheet)
            self.assertEqual(updated["items"]["R34"]["status"],"FAILED")
            self.assertEqual(sheet["items"]["R34"]["status"],"PENDING")
            self.assertEqual(updated["items"]["S17"],sheet["items"]["S17"])
            self.assertEqual([k for k,v in updated["items"].items() if v!=sheet["items"][k]],["R34"])
            bad = root/"bad"
            bad.mkdir()
            (bad/"transfer-tests.json").write_bytes(b"{}")
            with patch.object(close,"BASE",bad), self.assertRaises(ValueError):
                close.failure(root,report,sheet)
