"""A frozen host has exactly one opportunity to read the separately held inputs."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from contextlib import closing
import sqlite3
from tempfile import TemporaryDirectory
from threading import Barrier
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic
from core.synthesis.rounds import Round, SingleOpenRound
from tests.test_selection import HELD, make


class SingleOpen(TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Path(tmp.name)/"trials.sqlite"
        self.session = self.new()
        self.pin = self.session.start()["pin"]

    def new(self, name="trial"):
        return SingleOpenRound(self.db, name, make())

    def test_scope_and_pin_before_read(self):
        def unexpected():
            self.fail("unapproved input read")
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            Round(self.db, "trial", make()).evaluate(unexpected)
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            self.new("other").start(unexpected)
        other = self.new("other").start()["pin"]
        self.assertNotEqual(other, self.pin)
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            self.session.evaluate(unexpected, expected=other)
        self.assertFalse(self.session.audit(expected=self.pin)["spent"])
        result = self.new().evaluate(lambda: HELD, expected=self.pin)
        self.assertEqual(result["independent_access"], "unverified")
        self.assertEqual(result["status"], "evaluated")
        self.assertEqual(self.new().replay(expected=self.pin), dict(result, replayed=True))
        with self.assertRaisesRegex(Diagnostic, "E_ROUND"):
            self.new().evaluate(unexpected, expected=self.pin)

    def test_bad_input_is_spent_and_redacted(self):
        def read():
            state = self.new().audit(expected=self.pin)
            self.assertEqual((state["stage"], state["spent"]), ("opening", True))
            return [{"private_marker": "secret_value"}]
        with self.assertRaisesRegex(Diagnostic, "E_ROUND") as exc:
            self.session.evaluate(read, expected=self.pin)
        self.assertNotIn("private_marker", str(exc.exception))
        self.assertNotIn(b"secret_value", self.db.read_bytes())
        state = self.new().audit(expected=self.pin)
        self.assertEqual((state["stage"], state["failed_phase"]), ("failed", "opening"))
        with self.assertRaisesRegex(Diagnostic, "E_ROUND"):
            self.new().evaluate(lambda: self.fail("input retry"), expected=self.pin)
        with self.assertRaisesRegex(Diagnostic, "E_ROUND"):
            self.new().replay(expected=self.pin)

    def test_audit_rejects_inconsistent_state(self):
        with closing(sqlite3.connect(self.db)) as db, db:
            db.execute("UPDATE rounds SET stage='closed'")
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            self.new().audit(expected=self.pin)
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            self.new().replay(expected=self.pin)

    def test_interruption_and_evaluation_failure(self):
        def interrupt():
            raise KeyboardInterrupt
        with self.assertRaises(KeyboardInterrupt):
            self.session.evaluate(interrupt, expected=self.pin)
        self.assertEqual(self.new().audit(expected=self.pin)["stage"], "opening")
        with self.assertRaisesRegex(Diagnostic, "E_ROUND"):
            self.new().evaluate(lambda: self.fail("reopened"), expected=self.pin)
        trial = self.new("failure")
        pin = trial.start()["pin"]
        with patch.object(trial.experiment, "_evaluate", side_effect=RuntimeError("private")):
            with self.assertRaisesRegex(Diagnostic, "E_ROUND"):
                trial.evaluate(lambda: HELD, expected=pin)
        self.assertEqual(trial.audit(expected=pin)["failed_phase"], "evaluating")
        self.assertNotIn(b"private", self.db.read_bytes())

    def test_concurrent_readers_reserve_before_loading(self):
        barrier = Barrier(2, timeout=30)
        reads = []

        def attempt(number):
            session = self.new()
            original = session.experiment.freeze
            def ready(saved):
                result = original(saved)
                barrier.wait()
                return result
            def open_inputs():
                reads.append(number)
                return HELD
            with patch.object(session.experiment, "freeze", ready):
                try:
                    return session.evaluate(open_inputs, expected=self.pin)["status"]
                except Diagnostic as exc:
                    return exc.code

        with ThreadPoolExecutor(2) as pool:
            self.assertCountEqual(pool.map(attempt, [1, 2]), ["E_ROUND", "evaluated"])
        self.assertEqual(len(reads), 1)
        self.assertEqual(self.new().audit(expected=self.pin)["stage"], "closed")
