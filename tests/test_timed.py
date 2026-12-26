"""The evaluator cuts only at interpreter boundaries, charges the overrun and replays that prefix."""
from copy import deepcopy
from pathlib import Path
import json
from contextlib import closing
import sqlite3
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic, identity
from core.program import runtime
from core.synthesis import metered, paired, timed
from core.synthesis.contacts import GENESIS
from tests.test_contacts import contacts
from tests.test_paired import ARMS, BAD, DATA, EMPTY, LIMITS, TASK


def plan(ms=1,calls=50):
    policy = dict(population="public", size=len(DATA), limits=LIMITS, seen=[])
    return timed.TimedComparison("wall", TASK, ARMS, policy, calls, GENESIS, ms)


class Deadlines(TestCase):
    def session(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        comp = plan()
        panel = comp.assign(contacts(DATA),expected=comp.pin)
        s = timed.TimedRound(Path(tmp.name)/"test.db","wall",panel)
        report = s.start()
        s.head = report["history"]
        return s, report["pin"]

    def test_plan_pins_time_and_total_checkpoint_budget(self):
        for ms in (True,0,-1,None,1.5):
            with self.assertRaisesRegex(Diagnostic,"E_BUDGET"):
                plan(ms)
        with self.assertRaisesRegex(Diagnostic,"E_BUDGET"):
            plan(calls=12501)
        with self.assertRaisesRegex(Diagnostic,"E_EVIDENCE"):
            plan(2).assign(contacts(DATA),expected=plan().pin)

    def test_every_possible_cut_charges_exact_prefix_including_last_replay(self):
        program = ARMS[0][-1]
        for instance in (EMPTY,BAD):
            full = metered.attempt(program,TASK,instance,LIMITS,50)
            end = full["work"]["spent"]
            for n in range(1,end+1):
                ticks = [0]*(n-1)+[100]
                with patch.object(runtime,"_execution",wraps=runtime._execution) as run:
                    cell = metered.attempt(program,TASK,instance,LIMITS,50,
                                           clock=timed.BoundaryClock(100,saved=ticks))
                    self.assertEqual(run.call_count,n)
                self.assertIsNone(cell["objective"])
                self.assertEqual(cell["work"]["stop"],"time_limit")
                self.assertEqual(cell["work"]["checkpoints_ns"],ticks)
                self.assertEqual(cell["work"]["replays"],sum(not c.args[5] for c in run.call_args_list))
                work = metered.reconcile([cell],dict(per_slot=50,total=50,slot_ns=100))
                self.assertEqual((work["expired"],work["excess_ns"],work["spent"]),(1,0,n))
            if instance is BAD:
                self.assertEqual(cell["status"],"counterexample")
            else:
                self.assertEqual(cell["status"],"time_limit")

    def test_all_slots_and_no_clock_on_replay(self):
        s,pin = self.session()
        ticks = [v for i in range(8) for v in (i*2000000,i*2000000+1000007)]
        with patch.object(timed,"monotonic_ns",side_effect=ticks):
            report = s.evaluate(lambda:DATA,expected=pin)["evaluation"]
        work = report["work"]
        self.assertEqual((work["expired"],work["limited"],work["excess_ns"]),(8,8,56))
        self.assertEqual(work["observed_ns"],8000056)
        self.assertEqual(report["summary"]["move_first"]["unpaired"],4)
        self.assertEqual(s.audit(expected=pin)["recorded"],8)
        with patch.object(timed,"monotonic_ns",side_effect=AssertionError):
            replay = s.replay(expected=pin,result_pin=identity(paired.RESULT,report))
            self.assertEqual(replay["evaluation"],report)
        with self.assertRaisesRegex(Diagnostic,"E_ROUND"):
            s.evaluate(lambda:self.fail("second read"),expected=pin)

    def test_invalid_clocks_and_prefixes(self):
        cell = metered.attempt(ARMS[0][-1],TASK,EMPTY,LIMITS,2,clock=timed.BoundaryClock(20,saved=[3,4]))
        self.assertEqual(cell["status"],"checked")
        for times in ([True,4],[3,2],[20,21],[3,20],[-1,1],[3],[3,4,5]):
            damaged = deepcopy(cell)
            damaged["work"]["checkpoints_ns"] = times
            with self.assertRaises(Diagnostic):
                metered.reconcile([damaged],dict(per_slot=2,total=2,slot_ns=20))
        with self.assertRaisesRegex(Diagnostic,"E_SCOPE"):
            metered.reconcile([cell],dict(per_slot=2,total=2))

    def test_wrong_pin_before_call_and_reidentified_early_timeout(self):
        s,pin = self.session()
        with patch.object(timed,"monotonic_ns",return_value=17):
            report = s.evaluate(lambda:DATA,expected=pin)["evaluation"]
        with patch.object(runtime,"_execution",side_effect=AssertionError):
            with self.assertRaisesRegex(Diagnostic,"E_EVIDENCE"):
                s.replay(expected=pin,result_pin="wrong")
        cell = report["rows"][0]["greedy"]
        self.assertGreater(cell["work"]["spent"],1)
        cell["work"]["checkpoints_ns"][0] = 1000000
        with closing(sqlite3.connect(s.file)) as db, db:
            db.execute("UPDATE rounds SET outcome=?",(json.dumps(report),))
            db.execute("UPDATE paired_attempts SET digest=? WHERE slot=0",(identity(paired.RESULT,cell),))
        with self.assertRaisesRegex(Diagnostic,"E_EVIDENCE"):
            s.replay(expected=pin,result_pin=identity(paired.RESULT,report))

    def test_interruption_preserves_previous_cells_and_blocks_reopening(self):
        s,pin = self.session()
        with patch.object(timed,"monotonic_ns",side_effect=[0,1000001,2,1]):
            with self.assertRaisesRegex(Diagnostic,"E_ROUND"):
                s.evaluate(lambda:DATA,expected=pin)
        audit = s.audit(expected=pin)
        self.assertEqual((audit["stage"],audit["recorded"],audit["unrecorded"]),("failed",1,7))
        with self.assertRaisesRegex(Diagnostic,"E_ROUND"):
            s.evaluate(lambda:self.fail("second read"),expected=pin)
