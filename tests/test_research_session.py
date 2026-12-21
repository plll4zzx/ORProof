"""Use the same guarantee on both sides of a process boundary."""
import json
from pathlib import Path
import sqlite3
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic, load
from core.synthesis.attempts import Attempts
from frontends.cover_session import advance
from frontends.research import EXAMPLES
from library.cover_discovery import discover

DATA = load(EXAMPLES/"triangle.json")
GOAL = load(EXAMPLES/"goal.json")
ROOT = EXAMPLES.parents[1]


class HostSession(TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.db = Path(temp.name)/"work space.sqlite"

    def run_cli(self, *args, expected=0):
        command = [sys.executable, "-B", "-m", "frontends.research", "--goal", str(EXAMPLES/"goal.json"),
                   "--budget", "16", "--full", "--state", str(self.db), *args]
        result = subprocess.run(command, cwd=ROOT, capture_output=True, timeout=300)
        self.assertEqual(result.returncode, expected, result.stderr[-300:])
        return json.loads(result.stdout)

    def test_restart_rechecks_proof_and_preserves_the_more_economic_candidate(self):
        first = self.run_cli("--steps", "11")
        a = first["session"]
        self.assertEqual((a["charged"], a["remaining"], a["phase"]), (11, 5, "paused"))
        self.assertEqual(first["discovery"]["recommendation"], "apply/round.0")
        last = self.run_cli("--checkpoint", a["checkpoint"], "--steps", "100")
        b = last.pop("session")
        self.assertEqual((b["limit"], b["charged"], b["rechecked"], b["remaining"]), (16, 5, 11, 0))
        self.assertEqual(b["phase"], "finished")
        self.assertEqual(b["history"][:11], a["history"])
        self.assertEqual([row["name"] for row in b["history"]],
                         last["discovery"]["generated"]+last["attempts"])
        self.assertEqual(last["discovery"]["recommendation"], "apply/dual.1")
        self.assertEqual(last, discover(DATA, GOAL, budget=16))
        self.assertEqual(self.run_cli("--inspect-state")["session"]["checkpoint"], b["checkpoint"])
        wrong = self.run_cli("--checkpoint", a["checkpoint"], expected=1)
        self.assertEqual(wrong["diagnostic"]["code"], "E_STALE")

    def test_scope_and_instance_separation(self):
        a = advance(DATA, GOAL, self.db, budget=16, steps=1)["session"]
        first = a["checkpoint"]
        other = self.db.with_name("other.sqlite")
        b = advance(DATA, GOAL, other, budget=16, steps=1)["session"]
        self.assertNotEqual(a["scope"], b["scope"])
        with self.assertRaisesRegex(Diagnostic, "E_STALE"):
            advance(DATA, GOAL, self.db, budget=16, steps=1, expected=b["checkpoint"])
        with self.assertRaisesRegex(Diagnostic, "E_STALE"):
            advance(DATA, GOAL, self.db, budget=16)
        for edits in (dict(budget=17), dict(absent=["primal_dual@1"]),
                      dict(withdraw=["round.0.optimal"]), dict(data=dict(DATA, weights=[1, 1, 1])),
                      dict(goal=dict(GOAL, allow=["change_program"]))):
            kwargs = dict(data=DATA, goal=GOAL, state=self.db, budget=16, steps=1, expected=first)
            with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                advance(**dict(kwargs, **edits))
        with patch("frontends.cover_session._sources", return_value="unknown"), self.assertRaisesRegex(
                Diagnostic, "E_SCOPE"):
            advance(DATA, GOAL, self.db, budget=16, steps=1, expected=first)
        self.assertEqual(advance(DATA, GOAL, self.db, budget=16, inspect=True)["session"]["spent"], 1)

    def test_actual_exit_has_a_cost_and_no_saved_proof(self):
        # Exit this child after the reservation and before the generator returns.
        code = """import os, sys
from unittest.mock import patch
from tests.test_research_session import DATA, GOAL, advance
with patch('library.cover_discovery.double_cover', side_effect=lambda *args: os._exit(23)):
    advance(DATA, GOAL, sys.argv[1], budget=2)
"""
        child = subprocess.run([sys.executable, "-B", "-c", code, str(self.db)], cwd=ROOT, timeout=90)
        self.assertEqual(child.returncode, 23)
        restored = advance(DATA, GOAL, self.db, budget=2, inspect=True)
        self.assertEqual(restored["status"], "inspected")
        a = restored["session"]
        self.assertEqual((a["spent"], a["completed"], a["interrupted"], a["pending"]), (1, 0, 1, True))
        retry = advance(DATA, GOAL, self.db, budget=2, expected=a["checkpoint"])
        b = retry["session"]
        self.assertEqual((b["spent"], b["charged"], b["completed"], b["phase"]), (2, 1, 1, "exhausted"))
        self.assertFalse(b["pending"])
        self.assertEqual([row["status"] for row in b["history"]], ["interrupted", "generated"])
        again = advance(DATA, GOAL, self.db, budget=2, expected=b["checkpoint"])
        self.assertEqual(again["session"]["charged"], 0)
        self.assertEqual(again["status"], "unknown")
        self.assertIsNone(again["result"])

    def test_lost_proof_blocks_new_work_before_issuing_any_result(self):
        a = advance(DATA, GOAL, self.db, budget=16, steps=11)["session"]
        with patch("library.cover_research.verify_ratio", return_value={"status":"unknown"}), \
                self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            advance(DATA, GOAL, self.db, budget=16, expected=a["checkpoint"])
        after = advance(DATA, GOAL, self.db, budget=16, inspect=True)
        self.assertEqual(after["session"]["checkpoint"], a["checkpoint"])

    def test_malformed_or_truncated_journal(self):
        self.db.touch()
        with self.assertRaisesRegex(Diagnostic, "E_JOURNAL"):
            advance(DATA, GOAL, self.db, budget=16, inspect=True)
        for i, sql in enumerate(("DELETE FROM events WHERE seq=2",
                                 "UPDATE events SET result='{}' WHERE seq=2",
                                 "UPDATE events SET command='{}' WHERE seq=1",
                                 "UPDATE events SET head=zeroblob(64) WHERE seq=2")):
            p = self.db.with_name(str(i)+".sqlite")
            a = advance(DATA, GOAL, p, budget=16, steps=1)["session"]
            with sqlite3.connect(p) as db:
                db.execute(sql)
            db.close()
            with patch("library.cover_discovery.double_cover", side_effect=AssertionError), \
                    self.assertRaises(Diagnostic):
                advance(DATA, GOAL, p, budget=16, expected=a["checkpoint"])

    def test_concurrent_advance_and_incomplete_prefix(self):
        initial = Attempts(self.db, {}, 4)
        token = initial.snapshot()["checkpoint"]
        stale = Attempts(self.db, {}, 4, expected=token)
        calls = []
        def one(limit, meter):
            meter.begin("rule", "rule", {})
            calls.append(limit)
            meter.finish("proved", {})
            return dict(spent=1)
        a = initial.advance(one, 1)
        with self.assertRaisesRegex(Diagnostic, "E_STALE"):
            stale.advance(one, 1)
        self.assertEqual(calls, [1])
        cold = Attempts(self.db, {}, 4, expected=a["session"]["checkpoint"])
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            cold.advance(lambda limit, meter: dict(spent=0))

    def test_delayed_withdrawal_stays_in_effect(self):
        kwargs = dict(budget=16, withdraw=["dual.1.bound"])
        first = advance(DATA, GOAL, self.db, steps=1, **kwargs)
        self.assertEqual(first["discovery"]["deferred_withdrawals"], ["dual.1.bound"])
        second = advance(DATA, GOAL, self.db, steps=2, expected=first["session"]["checkpoint"], **kwargs)
        self.assertEqual(second["nodes"]["apply/dual.1.bound"]["status"], "withdrawn")
        self.assertEqual(second["session"]["rechecked"], 1)
        with self.assertRaisesRegex(Diagnostic, "E_DEPENDENCY"):
            discover(DATA, GOAL, budget=1, withdraw=["dual.1.forged"])
