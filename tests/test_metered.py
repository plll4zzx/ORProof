"""R44. Count interpreter entries outside the evaluation loop and keep every slot."""
from copy import deepcopy
import json
from pathlib import Path
from contextlib import closing
import sqlite3
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic, identity
from core.program import runtime
from core.synthesis import metered, paired
from tests.test_paired import ARMS, BAD, DATA, EMPTY, EQUAL, LIMITS, PANEL, TASK, study


def comparison(calls):
    return metered.MeteredComparison("test", TASK, ARMS, study().policy, calls)


class CallBudget(TestCase):
    def session(self, calls):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        plan = comparison(calls)
        panel = plan.assign(PANEL, expected=plan.pin)
        session = paired.PairedRound(Path(tmp.name)/"ledger.db", "test", panel)
        return session, session.start()["pin"]

    def test_budget_is_frozen_before_input(self):
        for invalid in (-1, True, None, 1.5, 0):
            with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
                comparison(invalid)
        plan = comparison(10)
        for different in (study(), comparison(11)):
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                different.assign(PANEL, expected=plan.pin)
        assigned = plan.assign(PANEL, expected=plan.pin)
        plan.calls += 1
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            assigned.freeze()

    def test_exact_calls_across_every_prefix_and_replay_cut(self):
        program = ARMS[0][-1]
        for instance in (EMPTY, BAD, EQUAL):
            leaves = runtime.explore(program, TASK, instance, **LIMITS)["executions"]
            # Independently reconstruct every fork by its prior action sequence.
            prefixes = set()
            for leaf in leaves:
                history = []
                for event in leaf["trace"]:
                    if "action" in event:
                        if len(event["allowed"]) > 1:
                            prefixes.add(tuple(history))
                        history.append(event["action"])
            end = len(prefixes) + 2*len(leaves)
            for cap in range(1,end+2):
                with self.subTest(cap=cap, instance=instance.id), \
                        patch.object(runtime, "_execution", wraps=runtime._execution) as run:
                    row = metered.attempt(program, TASK, instance, LIMITS, cap)
                    work = row["work"]
                    self.assertEqual(run.call_count, min(cap,end))
                    self.assertEqual(run.call_count, work["spent"])
                    replays = sum(not call.args[5] for call in run.call_args_list)
                    self.assertEqual(replays, work["replays"])
                    if cap < end:
                        self.assertIsNone(row["objective"])
                        self.assertEqual(work["stop"], "call_limit")
                    else:
                        self.assertEqual(work["forks"], len(prefixes))
                        self.assertEqual(work["replays"], len(leaves))
                        self.assertEqual(work["terminal_points"], sum(x["exit"]["checked_points"] for x in leaves))
                        for unit, n in work["verified_terminal_counts"].items():
                            self.assertEqual(n, sum(x["counts"][unit] for x in leaves))
        pending = metered.attempt(program, TASK, EMPTY, LIMITS, 1)
        self.assertEqual(pending["work"]["unverified"], "execution_checked")
        self.assertEqual(pending["status"], "call_limit")

    def test_complete_work_agrees_with_original_and_path_limit_is_separate(self):
        before = study()
        panel = before.assign(PANEL, expected=before.pin)
        old = panel._evaluate(*panel.freeze(), panel.inputs(DATA))
        session, pin = self.session(100)
        result = session.evaluate(lambda: DATA, expected=pin)["evaluation"]
        self.assertEqual(old["summary"], result["summary"])
        self.assertEqual(result["work"]["limited"], 0)
        self.assertEqual(session.replay(expected=pin)["evaluation"], result)
        for args, reason in ((dict(paths=1),"path_limit"), (dict(fuel=1),"E_FUEL"),
                             (dict(limit=1),"enumeration_limit")):
            row = metered.attempt(ARMS[0][-1], TASK, EQUAL, dict(LIMITS,**args), 100)
            self.assertIn(reason, row["reasons"])
            self.assertIsNone(row["objective"])

    def test_no_transfer_or_score_on_exhaustion_and_rehashed_ledger(self):
        session, pin = self.session(3)
        result = session.evaluate(lambda: DATA, expected=pin)["evaluation"]
        self.assertEqual(result["work"]["allocated"], 24)
        self.assertEqual(result["work"]["spent"] + result["work"]["unused"], 24)
        self.assertEqual(result["summary"]["move_first"]["total"], 4)
        self.assertEqual(session.audit(expected=pin)["recorded"], 8)
        self.assertEqual(session.replay(expected=pin)["evaluation"], result)
        with self.assertRaisesRegex(Diagnostic, "E_ROUND"):
            session.evaluate(lambda: self.fail("reopened"), expected=pin)
        row = result["rows"][0]["greedy"]
        row["work"]["spent"] -= 1
        row["work"]["unused"] += 1
        with closing(sqlite3.connect(session.file)) as db, db:
            db.execute("UPDATE rounds SET outcome=?", (json.dumps(result),))
            db.execute("UPDATE paired_attempts SET digest=? WHERE slot=0", (identity(paired.RESULT,row),))
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            session.replay(expected=pin)

    def test_fabricated_partial_score_and_missing_slot(self):
        row = metered.attempt(ARMS[0][-1], TASK, EMPTY, LIMITS, 1)
        allocation = dict(total=1, per_slot=1)
        self.assertEqual(metered.reconcile([row], allocation)["unreplayed"], 1)
        with self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
            metered.reconcile([], allocation)
        with self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
            metered.reconcile([dict(row, status="checked", objective=0)], allocation)
        for field, value in (("replays",1),("unused",False),("unverified",None),("replay_points",7)):
            damaged = deepcopy(row)
            damaged["work"][field] = value
            with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
                metered.reconcile([damaged], allocation)
