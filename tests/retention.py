"""POSIX scratch lifecycle tests. The Linux verifier is not executed here."""
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest import TestCase
from unittest.mock import patch

from core import admission, guard_state as state
from frontends import guarded as host
from tests.test_guarded import NOW, PIN, POLICY, REQUEST, raw


class Retention(TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name)/"private"
        self.policy = json.loads(POLICY.read_bytes())
        for module in (state,host):
            local = patch.object(module,"sys",SimpleNamespace(platform="linux"))
            local.start()
            self.addCleanup(local.stop)

    def records(self):
        return [json.loads(p.read_bytes()) for p in self.path.glob("copy-*.json")]

    def issue(self,request=REQUEST,worker=None,policy=None):
        active = self.policy if policy is None else policy
        with patch.object(host,"now",return_value=NOW), patch.object(
                host,"verify",side_effect=worker,return_value=("proved","1"*64)):
            return host.process(raw(request),active,"research",host.ROOT,b"x"*32,".",PIN,
                                state_dir=self.path,refresh=lambda: active)

    def test_crash_reclaims_before_reset_and_late_restore(self):
        # Both snapshots and the generated directory survive os._exit, since it
        # skips unwinding every Python context manager in the child.
        script = """
import os, sys
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch
sys.path.insert(0,str(Path.cwd()))
from frontends import guarded as g
from core import guard_state as s
from tests.test_guarded import NOW, PIN, POLICY, REQUEST, raw
policy=g.read_policy(POLICY)
def stop(base,*args):
    (base/"objects"/"partial").write_bytes(b"private")
    os._exit(17)
with patch.object(g,"sys",SimpleNamespace(platform="linux")), patch.object(s,"sys",SimpleNamespace(platform="linux")), \\
     patch.object(g,"now",return_value=NOW), patch.object(g,"verify",side_effect=stop):
    g.process(raw(REQUEST),policy,"research",g.ROOT,b"x"*32,".",PIN,state_dir=sys.argv[1])
"""
        child = subprocess.run([sys.executable,"-I","-B","-c",script,str(self.path)],cwd=host.ROOT,
                               capture_output=True,timeout=30)
        self.assertEqual(child.returncode,17,child.stderr)
        entry, = self.records()
        scratch = self.path/("scratch-"+entry["incident"])
        self.assertEqual(len(list(scratch.glob("*/ticket/*.json"))),2)
        self.assertEqual(len([p for p in scratch.glob("*/data/**/*") if p.is_file()]),6)
        self.assertEqual(len(list(scratch.glob("*/objects/partial"))),1)
        self.assertEqual(entry["state"],"active")
        row = state.inspect(self.path)
        self.assertEqual(row["state"],"running")
        self.assertFalse(scratch.exists())
        entry, = self.records()
        self.assertEqual(entry["state"],"interrupted")
        self.assertGreater(entry["cleared_ns"],0)
        with self.assertRaisesRegex(admission.Denied,"stopped"):
            self.issue()
        state.inspect(self.path,reset=row["incident"])
        scratch.mkdir(mode=0o700)
        (scratch/"old-input").write_bytes(b"private")
        def check(*args):
            self.assertFalse(scratch.exists())
            return "proved","1"*64
        self.issue(worker=check)
        restored, = [r for r in self.records() if r["restored"]]
        self.assertEqual((restored["incident"],restored["restored"]),(entry["incident"],1))
        self.assertFalse(list(self.path.glob("scratch-*")))

    def test_explicit_withdrawal_affects_all_receipts_and_prevents_replay(self):
        first = self.issue()
        replay = dict(REQUEST,operation="replay",expect=first["evidence"])
        self.assertEqual(self.issue(replay)["status"],"replayed")
        other = self.issue(dict(REQUEST,case="pack"))
        for _ in range(2):
            result = state.withdraw(self.path,first["case_ref"])
            self.assertEqual(result,dict(state="withdrawn",cases=[first["case_ref"]]))
        withdrawn = [r for r in self.records() if r["withdrawn_ns"]]
        self.assertEqual(len(withdrawn),2)
        self.assertTrue(all(r["state"]=="cleared" for r in withdrawn))
        with patch.object(host,"snapshot") as fetch:
            for req in (REQUEST,replay):
                with self.assertRaisesRegex(admission.Denied,"policy"):
                    self.issue(req)
            fetch.assert_not_called()
        self.assertEqual(self.issue(dict(REQUEST,case="pack")),other)
        renewed = deepcopy(self.policy)
        renewed["cases"]["schedule"]["from"] = "2027-01-01T00:00:00Z"
        self.assertNotEqual(self.issue(policy=renewed)["case_ref"],first["case_ref"])
        with self.assertRaisesRegex(admission.Denied,"replay"):
            self.issue(replay,policy=renewed)
        for row in self.records():
            self.assertEqual(set(row),{"incident","case","grant","restored","schema","state",
                                       "cleared_ns","withdrawn_ns"})
            self.assertNotIn("schedule",str(row))

    def test_inflight_revocation_survives_policy_rollback(self):
        original = deepcopy(self.policy)
        first = self.issue()
        def remove(*args):
            self.policy["cases"].clear()
            return "proved","1"*64
        with self.assertRaisesRegex(admission.Denied,"case"):
            self.issue(worker=remove)
        rows = self.records()
        self.assertEqual({r["state"] for r in rows},{"withheld","cleared"})
        self.assertTrue(all(r["case"]==first["case_ref"] and r["withdrawn_ns"] for r in rows))
        self.assertFalse(list(self.path.glob("scratch-*")))
        with self.assertRaisesRegex(admission.Denied,"policy"):
            self.issue(policy=original)

    def test_final_authorization_still_holds_host_lock(self):
        original = deepcopy(self.policy)
        checked = []
        def refresh():
            if not list(self.path.glob("scratch-*")):
                with self.assertRaisesRegex(admission.Denied,"busy"):
                    state.inspect(self.path)
                checked.append(True)
                return dict(self.policy,cases={})
            return self.policy

        with patch.object(host,"now",return_value=NOW), patch.object(
                host,"verify",return_value=("proved","1"*64)):
            with self.assertRaisesRegex(admission.Denied,"case"):
                host.process(raw(REQUEST),self.policy,"research",host.ROOT,b"x"*32,".",PIN,
                             state_dir=self.path,refresh=refresh)
        self.assertEqual(checked,[True])
        with self.assertRaisesRegex(admission.Denied,"policy"):
            self.issue(policy=original)

    def test_withdrawal_during_final_cleanup(self):
        old = deepcopy(self.policy)
        erase = state._erase
        def last(fd,name):
            erase(fd,name)
            self.policy["cases"].clear()
        with patch.object(state,"_erase",side_effect=last), self.assertRaisesRegex(admission.Denied,"case"):
            self.issue()
        row, = self.records()
        self.assertGreater(row["withdrawn_ns"],0)
        with self.assertRaisesRegex(admission.Denied,"policy"):
            self.issue(policy=old)

    def test_interrupted_withdrawal_reaches_every_affected_record(self):
        first = self.issue()
        self.issue()
        save = state._record
        def stop(fd,row):
            save(fd,row)
            raise OSError("interrupted after one durable withdrawal")
        with patch.object(state,"_record",side_effect=stop), self.assertRaises(OSError):
            state.withdraw(self.path,first["case_ref"])
        self.assertEqual(sum(bool(r["withdrawn_ns"]) for r in self.records()),1)
        with self.assertRaisesRegex(admission.Denied,"policy"):
            self.issue()
        rows = self.records()
        self.assertTrue(all(r["withdrawn_ns"] for r in rows))
        self.assertEqual(len({r["withdrawn_ns"] for r in rows}),1)

    def test_unowned_tree_link_or_corrupt_log_fails_closed(self):
        self.issue()
        saved, = self.records()
        root = self.path/("scratch-"+saved["incident"])
        sentinel = self.path.parent/"sentinel"
        sentinel.write_text("keep")
        foreign = self.path/("scratch-"+"0"*32)
        foreign.mkdir()
        with self.assertRaisesRegex(admission.Denied,"isolation"):
            state.inspect(self.path)
        self.assertTrue(foreign.exists())
        foreign.rmdir()
        root.mkdir(mode=0o700)
        link = root/"outside"
        link.symlink_to(sentinel)
        with self.assertRaisesRegex(admission.Denied,"isolation"):
            self.issue()
        self.assertEqual(sentinel.read_text(),"keep")
        link.unlink()
        os.link(sentinel,link)
        with self.assertRaisesRegex(admission.Denied,"isolation"):
            state.inspect(self.path)
        self.assertEqual(sentinel.read_text(),"keep")
        link.unlink()
        log, = self.path.glob("copy-*.json")
        log.write_text("null")
        with self.assertRaisesRegex(admission.Denied,"isolation"):
            self.issue()
        self.assertTrue(root.exists())

    def test_erase_failure_keeps_stop_record_and_refuses_early_reset(self):
        with patch.object(state,"_erase",side_effect=OSError("disk")):
            with self.assertRaises(OSError):
                self.issue()
            row = json.loads((self.path/state.FILE).read_bytes())
            self.assertEqual(row["state"],"stopped")
            with self.assertRaises(OSError):
                state.inspect(self.path,reset=row["incident"])
            self.assertEqual(json.loads((self.path/state.FILE).read_bytes()),row)
        self.assertEqual(state.inspect(self.path)["state"],"stopped")
        self.assertFalse(list(self.path.glob("scratch-*")))
        self.assertEqual(state.inspect(self.path,reset=row["incident"])["reason"],"reset")
