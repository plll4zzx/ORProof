"""Synthetic delivery and archive tests. No fake kernel or metering receipts."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from tests.p7 import machine_public as bridge, machine_public_review as review
from tests.p7 import machine_study as study, machine_trial as trial
from tests.p7.machine_controls import selection


class PublicReview(TestCase):
    def setUp(self):
        d = TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.root = Path(d.name)
        raw,self.ref = selection([4,3,1])
        self.doc = study.packet(dict(interface=study.INTERFACE,limits=study.LIMITS),raw,17,"C",self.ref)
        self.meta = dict(packet=trial.digest(self.doc),prompt=trial.packing.digest(bridge.prompt(self.doc).encode()))
        self.step = self.root/"0"
        self.step.mkdir()
        self.payload = trial.encoded(dict(self.ref,rationale="minimum of a single choice"))
        (self.step/"response.json").write_bytes(self.payload)
        self.start = dict(agent="one",start=1,prompt=self.meta["prompt"],parent=self.meta["prompt"])
        self.info = dict(self.start,seconds=8,response=trial.packing.digest(self.payload),
                         transport="organizer_transcription",timing="includes_dispatch_and_collection",
                         usage="unmetered")
        self.result = dict(delivery=trial.digest(self.info),parent=self.meta["prompt"],
                           packet=self.meta["packet"],state="execution_failed",failure={"error":"test"},
                           external_usage="not_attested",isolation="context_only",elapsed=10,check_seconds=2)
        for name,obj in [("start",self.start),("delivery",self.info),("outcome",self.result)]:
            self.save(name,obj)

    def save(self,name,obj):
        (self.step/(name+".json")).write_bytes(trial.encoded(obj))

    def check(self):
        return review.inspect(self.root,self.doc,self.meta,None,None,self.root/"unused")

    def test_flat_only(self):
        self.assertEqual(bridge.parse(self.payload)["candidate"],self.ref)
        for payload in (self.payload.replace(b'"parts"',b'"parts":[],"parts"'),
                        trial.encoded(dict(candidate=self.ref,rationale="nested")),
                        trial.encoded(dict(self.ref,rationale=" ")),
                        trial.encoded(dict(self.ref,x=[1],rationale="given point"))):
            with self.assertRaises(ValueError):
                bridge.parse(payload)

    def test_only_common_interface_in_c_and_seed_bound(self):
        text = bridge.prompt(self.doc)
        self.assertIn(self.doc["model"].strip(),text)
        for extra in ("given=","initial=","feedback=","algorithm Pick"):
            self.assertNotIn(extra,text)
        self.assertNotEqual(text,bridge.prompt(dict(self.doc,seed=29)))

    def test_history_and_identity(self):
        self.assertEqual(self.check()["state"],"execution_failed")
        self.assertIsNone(self.check()["final"])
        for agent,parent in (("two",self.meta["prompt"]),("one","wrong")):
            with self.assertRaises(ValueError):
                review.receipt(self.step,self.meta,parent,agent,0)
        (self.root/"2").mkdir()
        with self.assertRaisesRegex(ValueError,"non-contiguous"):
            self.check()

    def test_usage_and_time(self):
        for change in (dict(external_usage="attested"),dict(isolation="external"),
                       dict(elapsed=9),dict(check_seconds=-1,elapsed=7),dict(state="over_budget"),
                       dict(feedback={"passed":True})):
            self.save("outcome",dict(self.result,**change))
            with self.assertRaises(ValueError):
                self.check()
        self.save("outcome",self.result)
        self.save("delivery",dict(self.info,seconds=True))
        with self.assertRaises(ValueError):
            self.check()

    def test_timeout_retained_and_cannot_continue(self):
        self.save("outcome",dict(self.result,check_seconds=899,elapsed=907,state="over_budget"))
        self.assertEqual(self.check()["state"],"over_budget")
        self.assertIsNone(self.check()["final"])
        (self.root/"1").mkdir()
        with self.assertRaisesRegex(ValueError,"after closure"):
            self.check()

    def test_snapshot_and_payload_binding(self):
        (self.root/"delivery.json").write_bytes(trial.encoded(self.meta))
        pin = trial.digest(self.meta)
        snap = review.inventory(self.root,pin)
        (self.step/"response.json").write_bytes(self.payload+b" ")
        with self.assertRaisesRegex(ValueError,"changed snapshot"):
            review.cohort(None,self.root,snap,None)
        with self.assertRaisesRegex(ValueError,"delivery"):
            review.receipt(self.step,self.meta,self.meta["prompt"],None,0)
