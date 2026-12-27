"""Test the organizer ledger independently of the mathematical checker."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from tests.p7 import machine_session as ss

DOC = dict(common=dict(limits=dict(seconds=900,tokens=100,tool_calls=0,threads=1,
                                    memory_bytes=2048,attempts=3)),
           remaining_seconds=860,remaining_attempts=2)
ENTRY = dict(submission=dict(candidate={},rationale="development fixture"),
             usage=dict(tokens=30,threads=1,seconds=100,peak_bytes=1024,tool_calls=0))
PIN = "1"*64


class Session(TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)/"attempts"
        self.entry = deepcopy(ENTRY)
        self.load = self.enterContext(patch.object(ss.study,"load_packet",return_value=DOC))
        self.run = self.enterContext(patch.object(ss.study,"submit",return_value={"passed":False}))

    def step(self, head=PIN):
        return ss.advance(None,PIN,head,self.root,self.entry)

    def test_replay_and_initial_time_charged_and_attempts_capped(self):
        with patch.object(ss,"perf_counter",side_effect=[0,1,7,10,11,23]):
            a = self.step()
            b = self.step(a["head"])
        self.assertFalse(a["closed"])
        self.assertTrue(b["closed"])
        self.assertEqual(self.run.call_args.args[2],[ENTRY["submission"]]*2)
        history,totals,done = ss.restore(self.root,DOC,PIN,b["head"])
        self.assertTrue(done)
        self.assertEqual(len(history),2)
        self.assertEqual(totals["seconds"],40+200+7+13)
        self.assertEqual(totals["tokens"],60)
        self.assertEqual(totals["peak_bytes"],1024)
        with self.assertRaisesRegex(ValueError,"session closed"):
            self.step(b["head"])

    def test_overrun_kept_no_feedback_or_second_check(self):
        h = self.step()["head"]
        self.entry["usage"].update(tokens=71,threads=2,tool_calls=1,peak_bytes=2049)
        b = self.step(h)
        self.assertEqual(b["state"],"over_budget")
        self.assertIsNone(b["feedback"])
        self.assertEqual(self.run.call_count,1)
        r = ss.read(self.root/"1/receipt.json")
        self.assertEqual(set(r["exceeded"]),{"tokens","threads","tool_calls","memory_bytes"})
        self.assertEqual(r["isolation"],"not_attested")

    def test_no_late_success_and_no_free_tool_failure(self):
        self.run.return_value = {"passed":True}
        with patch.object(ss,"perf_counter",side_effect=[0,1,761]):
            b = self.step()
        self.assertEqual(b["state"],"over_budget")
        self.assertIsNone(b["feedback"])
        self.root = self.root.parent/"failed"
        self.run.side_effect = RuntimeError("checker failed")
        b = self.step()
        self.assertEqual(b["state"],"execution_failed")
        self.assertTrue(b["closed"])
        self.assertTrue((self.root/"0/failure.json").is_file())

    def test_reject_rollback_edit_and_deleted_suffix(self):
        a = self.step()
        with self.assertRaisesRegex(ValueError,"head"):
            self.step()
        b = self.step(a["head"])
        (self.root/"1").rename(self.root.parent/"withheld")
        with self.assertRaisesRegex(ValueError,"head"):
            self.step(b["head"])
        (self.root/"0/entry.json").write_bytes(b"{}")
        with self.assertRaisesRegex(ValueError,"altered"):
            self.step(a["head"])

    def test_invalid_counters(self):
        for name,v in (("seconds",-1),("seconds",float("nan")),("threads",False),
                       ("peak_bytes",0),("tokens",0),("tool_calls",-3)):
            with self.assertRaises(ValueError):
                ss.account(None,dict(ENTRY["usage"],**{name:v}),0,DOC)
