"""Crash, rollback, concurrent writers and proof replay on a real host journal."""
from copy import deepcopy
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
import unittest
from unittest.mock import patch

from core.math import Diagnostic, load
from frontends import research_host as h
from tests.p7.unweighted import ROOT, PIN

GRANT = load(ROOT/"examples/p7/session/grant.json")


@unittest.skipUnless(os.name == "posix", "POSIX host lock")
class Host(unittest.TestCase):
    def setUp(self):
        work = TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.initial = h.host(self.root, GRANT, PIN, "init")
        self.token = self.initial["checkpoint"]

    def advance(self, limit, expected=None):
        return h.host(self.root, GRANT, PIN, "advance", expected=expected or self.token, limit=limit)

    def read(self):
        return h.host(self.root, GRANT, PIN, "inspect")

    def test_crash_and_concurrent_resume(self):
        # Stop precisely inside the worker, after the durable reservation.
        script = """
import sys, time
from pathlib import Path
from frontends import research_host as h
from core.math import load
def wait(*args):
    Path(sys.argv[1], "executing").touch()
    time.sleep(60)
h.execute = wait
h.host(sys.argv[1], load(Path('examples/p7/session/grant.json')), sys.argv[2],
       'advance', limit=18, expected=sys.argv[3])
"""
        with subprocess.Popen([sys.executable, "-B", "-c", script, str(self.root), PIN, self.token],
                              cwd=ROOT) as child:
            try:
                until = time.monotonic()+15
                while not (self.root/"executing").exists():
                    self.assertIsNone(child.poll())
                    self.assertLess(time.monotonic(), until)
                    time.sleep(.02)
                with self.assertRaisesRegex(Diagnostic, "E_BUSY"):
                    self.advance(18)
            finally:
                child.kill()
                child.wait()
        status = self.read()
        self.assertEqual(status["remaining"], 62)
        self.assertEqual(status["history"][0]["status"], "interrupted")
        with self.assertRaisesRegex(Diagnostic, "E_STALE"):
            self.advance(18)
        first = self.advance(19, status["checkpoint"])
        self.assertEqual(first["remaining"], 44)
        self.assertEqual(first["result"]["attempts"][0]["status"], "rejected")
        full = self.advance(24, first["checkpoint"])
        self.assertEqual(full["result"], h.execute(GRANT, PIN, 24))
        self.assertEqual(full["remaining"], 5)
        self.assertEqual([r["charged"] for r in full["history"]], [18, 18, 39])
        self.assertGreater(full["history"][-1]["wall_ns"], 0)
        self.assertEqual(full["history"][-1]["outcome"], "policy_complete")
        self.assertEqual(self.read()["history"], full["history"])

    def test_authority_revoke_and_database_rollback(self):
        db, = self.root.glob("*.sqlite")
        before = db.read_bytes()
        for key in ("project", "budget", "goal", "withdraw"):
            grant = deepcopy(GRANT)
            if key == "project":
                grant["project"] = "other"
            elif key == "budget":
                grant["budget"] += 1
            elif key == "goal":
                grant["request"]["goal"]["allow"] = []
            else:
                grant["request"]["withdraw"] = ["round.0.optimal"]
            with self.assertRaises(Diagnostic):
                h.host(self.root, grant, PIN, "advance", expected=self.token, limit=1)
        self.assertEqual(self.read(), self.initial)
        revoked = h.host(self.root, GRANT, PIN, "revoke", expected=self.token)
        with self.assertRaisesRegex(Diagnostic, "E_AUTHORITY"):
            self.advance(1, revoked["checkpoint"])
        db.write_bytes(before)
        with self.assertRaisesRegex(Diagnostic, "E_STALE"):
            self.advance(1)
        db.unlink()
        with self.assertRaisesRegex(Diagnostic, "E_STALE"):
            h.host(self.root, GRANT, PIN, "init")

    def test_repeated_failure_charges_and_exhausts(self):
        with patch.object(h, "execute", side_effect=RuntimeError("failed")) as work:
            for i in range(3):
                with self.assertRaisesRegex(RuntimeError, "failed"):
                    self.advance(24, self.read()["checkpoint"])
                self.assertEqual(self.read()["remaining"], 80-24*(i+1))
            with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
                self.advance(24, self.read()["checkpoint"])
            self.assertEqual(work.call_count, 3)
        self.assertEqual(self.read()["remaining"], 8)

    def test_stale_or_changed_prefix_cannot_publish(self):
        start = self.advance(1)
        with self.assertRaisesRegex(Diagnostic, "E_STALE"):
            self.advance(2)
        for invalid in (True, 0, 1, 25):
            with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
                self.advance(invalid, start["checkpoint"])
        with patch.object(h, "execute", return_value={"spent": 0}) as work:
            with self.assertRaisesRegex(Diagnostic, "E_REPLAY"):
                self.advance(2, start["checkpoint"])
            self.assertEqual(work.call_count, 1)
        self.assertEqual(self.read()["remaining"], 76)

    def test_transfer_restarts_with_same_permissions(self):
        grant = dict(GRANT, grant="transfer", engine="transfer", request=load(ROOT/"examples/p7/session/transfer.json"))
        initial = h.host(self.root, grant, PIN, "init")
        first = h.host(self.root, grant, PIN, "advance", expected=initial["checkpoint"], limit=3)
        self.assertEqual(len(first["result"]["conjectures"]), 2)
        second = h.host(self.root, grant, PIN, "advance", expected=first["checkpoint"], limit=4)
        self.assertEqual(second["remaining"], 70)
        self.assertEqual(second["result"]["conjectures"][-1]["status"], "accepted")
        self.assertEqual(second["result"]["conjectures"][:2], first["result"]["conjectures"])
