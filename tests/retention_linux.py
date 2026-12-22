"""Exercise an independent Linux host check and a late restore, without installation."""
from datetime import timedelta
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
from unittest import TestCase
from unittest.mock import patch

from core import admission
from frontends import guarded as host
from tests.test_guarded import PIN, POLICY, REQUEST, raw


def issue(policy, state):
    return host.process(raw(REQUEST),policy,"research",host.ROOT,b"x"*32,".",PIN,
                        state_dir=state,refresh=lambda:policy)


def crash(base, *args):
    (base/"objects"/"partial").write_bytes(b"synthetic")
    os._exit(17)


def counts(path):
    return [sum(f.is_file() for f in path.glob("*/"+name+"/**/*")) for name in ("data","ticket","objects")]


class HostInspection(TestCase):
    def test_deadline_and_backup_restore_without_new_work(self):
        self.assertEqual(sys.platform,"linux")
        with TemporaryDirectory() as tmp:
            state = Path(tmp)/"state"
            backup = Path(tmp)/"backup"
            command = [sys.executable,"-B","-S","-m"]
            def inspect(*args):
                proc = subprocess.run([*command,"core.guard_state","--state-dir",state,*args],
                                      cwd=host.ROOT,capture_output=True,check=True,timeout=10)
                return json.loads(proc.stdout)

            policy = json.loads(POLICY.read_bytes())
            start = host.now()
            grant = policy["cases"]["schedule"]
            grant["from"] = (start-timedelta(seconds=5)).strftime("%Y-%m-%dT%H:%M:%SZ")
            grant["until"] = (start+timedelta(seconds=6)).strftime("%Y-%m-%dT%H:%M:%SZ")
            deadline = admission.timestamp(grant["until"]).timestamp()
            with patch.object(host,"verify",return_value=("proved","1"*64)):
                ref = issue(policy,state)["case_ref"]
            child = subprocess.run([*command,"tests.retention_linux",state],cwd=host.ROOT,
                                   input=raw(policy),capture_output=True,timeout=10)
            self.assertEqual(child.returncode,17,child.stderr)
            scratch, = state.glob("scratch-*")
            self.assertEqual(counts(scratch),[6,2,1])
            shutil.copytree(scratch,backup)

            # The host initiates inspection separately. No subsequent client is required.
            stopped = inspect()
            self.assertLess(time.time(),deadline)
            self.assertEqual(stopped["state"],"running")
            self.assertFalse(scratch.exists())
            self.assertEqual(inspect("--withdraw",ref),dict(cases=[ref],state="withdrawn"))
            time.sleep(max(0,deadline+0.05-time.time()))

            # Restore only scratch data. Never roll back trusted host metadata.
            shutil.copytree(backup,scratch)
            self.assertEqual(counts(scratch),[6,2,1])
            with patch.object(host,"snapshot",side_effect=AssertionError("read expired inputs")):
                with self.assertRaisesRegex(admission.Denied,"window"):
                    issue(policy,state)
            self.assertEqual(inspect(),stopped)
            self.assertFalse(scratch.exists())
            records = [json.loads(f.read_bytes()) for f in state.glob("copy-*.json")]
            self.assertEqual(len(records),2)
            self.assertTrue(all(r["withdrawn_ns"] for r in records))
            self.assertEqual(sum(r["restored"] for r in records),1)
            self.assertEqual(sorted(r["state"] for r in records),["cleared","interrupted"])


if __name__=="__main__":
    with patch.object(host,"verify",side_effect=crash):
        issue(json.load(sys.stdin),Path(sys.argv[1]))
