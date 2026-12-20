"""Explicit Linux acceptance suite. Missing runtime dependencies are errors."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
from unittest import TestCase
from unittest.mock import patch

from core import admission as a
from core import guard_state as state
from core.isolation import mount, python_runtime, sandbox
from formal.isolated import LeanHost
from frontends import guarded as g
from tests.test_guarded import MARKER, PIN, POLICY, REQUEST, raw

SDK = os.environ.get("ORPROOF_LINUX_LEAN")


class LinuxGuard(TestCase):
    @classmethod
    def setUpClass(cls):
        if sys.platform != "linux" or not SDK or not (Path(SDK)/"bin/lean").is_file():
            raise RuntimeError("requires Linux x86-64 and ORPROOF_LINUX_LEAN pointing to a Lean SDK")
        directory = TemporaryDirectory(dir="/tmp")
        cls.addClassCleanup(directory.cleanup)
        cls.runtime = Path(directory.name)

    def setUp(self):
        tmp = TemporaryDirectory(dir="/tmp")
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.key = self.tmp/"secret"
        self.key.write_bytes(os.urandom(32))
        self.key.chmod(0o600)
        self.policy = json.loads(POLICY.read_bytes())

    def cli(self, request, *, pin=PIN, root=g.ROOT, code=None, runtime=None):
        policy = self.tmp/"policy.json"
        policy.write_bytes(raw(self.policy))
        args = [sys.executable, "-B", "-S", "-m", "frontends.guarded", "--policy", policy,
                "--root", root, "--sdk", SDK, "--actor", "research", "--key-file", self.key,
                "--baseline", pin, "--state-dir", runtime or self.runtime]
        proc = subprocess.run(args, input=raw(request), capture_output=True, cwd=g.ROOT, timeout=270)
        self.assertEqual(proc.stderr, b"")
        self.assertNotIn(MARKER.encode(), proc.stdout)
        self.assertNotIn(str(self.tmp).encode(), proc.stdout)
        self.assertNotIn(self.key.read_bytes().hex().encode(), proc.stdout)
        receipt = json.loads(proc.stdout)
        self.assertEqual(proc.returncode, int(code is not None), receipt)
        self.assertEqual(receipt["publication"], "withheld")
        if code:
            self.assertEqual(receipt["code"], code)
            self.assertEqual(receipt["status"], "rejected")
            self.assertLessEqual(set(receipt), {"schema","status","code","publication","request_ref"})
        else:
            self.assertEqual(set(receipt), {"schema","status","case_ref","evidence","claim","scope",
                                            "family","publication","request_ref"})
            self.assertEqual(receipt["family"], "open")
            self.assertEqual(receipt["scope"], "instance_decision")
            self.assertEqual(receipt["claim"], "proved")
            for k in ("case_ref","evidence","request_ref"):
                self.assertRegex(receipt[k], "^[a-f0-9]{64}$")
        return receipt

    def test_isolated_interpreter(self):
        public = self.tmp/"allowed"
        public.write_text("input")
        script = """
import os, socket, sys
sys.path.insert(0, '/pkg')
from core.isolation import profile
profile(initial=False)
assert 'PRIVATE' not in os.environ
assert open('/input').read() == 'input'
for call in (lambda:open(sys.argv[1]), lambda:open('/input','w'), lambda:open('/output','w'),
             lambda:socket.socket(), lambda:os.fork(), lambda:os.execv('/usr/bin/python3',['python3','-V'])):
    try: call()
    except OSError: continue
    raise RuntimeError('access allowed')
print('denied')
"""
        args = ["/usr/bin/python3", "-I", "-B", "-S", "-c", script, str(self.key)]
        binds = python_runtime()+mount(g.ROOT/"core", "/pkg/core")+mount(public, "/input")
        with patch.dict(os.environ, PRIVATE=MARKER), sandbox(args, binds, time.monotonic()+15) as pipe:
            pipe.send(b"", final=True)
            self.assertEqual(pipe.receive(), b"denied\n")
            self.assertEqual(pipe.wait(), 0)
        self.assertEqual(public.read_text(), "input")
        with self.assertRaisesRegex(a.Denied, "timeout"):
            with sandbox(args[:5]+["import time;time.sleep(30)"], binds, time.monotonic()+0.5) as pipe:
                pipe.receive()
        self.assertIsNotNone(pipe.proc.poll())

    def test_isolated_lean(self):
        objects = self.tmp/"objects"
        objects.mkdir()
        host = LeanHost(SDK, g.ROOT/"formal", objects, time.monotonic()+40)
        for cmd in (["build","../Other"], ["env","sh"], ["check"]):
            with self.assertRaises(a.Denied):
                host.handle(cmd, None)
        program = f'''import Std
def probe : IO Unit := do
  if (← System.FilePath.pathExists "{self.key}") then throw (IO.userError "visible")
  try
    IO.FS.writeFile "/objects/change" "x"
  catch _ =>
    IO.println "denied"
#eval probe
'''
        with state.supervise(self.runtime):
            rc, log = host.invoke(["--stdin"], program.encode())
        self.assertEqual(rc, 0, log[:200])
        self.assertIn("denied", log)
        self.assertFalse((objects/"change").exists())

    def test_abnormal_lean_stops_new_requests(self):
        runtime = self.runtime
        staging = []
        original = g.stage

        def stage(base, *args):
            staging.append(base)
            original(base, *args)

        # Real interpreter sandbox, actual staging and cleanup. No Lean crash.
        with patch.object(g, "stage", side_effect=stage), \
             patch.object(LeanHost, "_invoke", return_value=(139, MARKER.encode())) as invoke:
            with self.assertRaisesRegex(state.LeanFailure, "kernel") as error:
                g.process(raw(REQUEST), self.policy, "research", g.ROOT, self.key.read_bytes(),
                          SDK, PIN, state_dir=runtime)
            self.assertEqual(g.rejected(error.exception)["code"], "kernel")
            invoke.assert_called_once()
        self.assertEqual(len(staging), 1)
        self.assertFalse(staging[0].exists())
        row = state.inspect(runtime)
        self.assertEqual((row["state"], row["reason"]), ("stopped", "signal"))
        self.assertGreater(row["child_maxrss_kib"], 0)
        self.assertNotIn(MARKER, (runtime/state.FILE).read_text())
        self.assertNotIn(str(self.tmp), (runtime/state.FILE).read_text())
        self.assertEqual((runtime/state.FILE).stat().st_mode & 0o777, 0o600)
        self.cli(dict(REQUEST, case="pack"), runtime=runtime, code="stopped")
        self.cli(dict(REQUEST, operation="replay", expect="0"*64), runtime=runtime, code="stopped")
        self.assertEqual(state.inspect(runtime), row)
        with self.assertRaises(a.Denied):
            state.inspect(runtime, reset="wrong")
        self.assertEqual(state.inspect(runtime, reset=row["incident"])["state"], "ready")
        with self.assertRaises(a.Denied):
            state.inspect(runtime, reset=row["incident"])
        # A new process must start from source and produce independently replayable evidence.
        first = self.cli(REQUEST, runtime=runtime)
        second = self.cli(dict(REQUEST, operation="replay", expect=first["evidence"]), runtime=runtime)
        self.assertEqual(first["evidence"], second["evidence"])
        self.assertEqual(state.inspect(runtime)["reason"], "finished")

    def test_guard_failure_classification(self):
        runtime = self.tmp/"state"
        for result, reason in [((-11, b""), "signal"), ((137, b""), "signal"),
                               ((2, b""), "exit"), ((139, b"\xff"), "signal"),
                               (a.Denied("timeout"), "timeout"), (a.Denied("budget"), "budget"),
                               (BrokenPipeError(MARKER), "transport")]:
            host = LeanHost(SDK, g.ROOT/"formal", self.tmp, time.monotonic()+10)
            with self.subTest(reason=reason), patch.object(host, "_invoke", side_effect=[result]) as run:
                with self.assertRaises(state.LeanFailure), state.supervise(runtime):
                    host.invoke(["--version"])
                row = state.inspect(runtime)
                self.assertEqual((row["state"],row["reason"]), ("stopped",reason))
                with self.assertRaisesRegex(a.Denied, "stopped"):
                    host.invoke(["--version"])
                run.assert_called_once()
                state.inspect(runtime, reset=row["incident"])
        host = LeanHost(SDK, g.ROOT/"formal", self.tmp, time.monotonic()+10)
        with patch.object(host, "_invoke", side_effect=[(1,b"invalid proof"),(0,b"ok")]):
            with state.supervise(runtime):
                self.assertEqual(host.invoke(["--stdin"])[0], 1)
            with state.supervise(runtime):
                self.assertEqual(host.invoke(["--stdin"])[0], 0)
        self.assertEqual(state.inspect(runtime)["state"], "ready")
        with patch("formal.isolated.os.access", return_value=False), patch.object(host, "_invoke") as run:
            with self.assertRaises(state.LeanFailure), state.supervise(runtime):
                host.invoke(["--version"])
            run.assert_not_called()
        self.assertEqual(state.inspect(runtime)["reason"], "environment")

    def test_host_interruption_and_exclusion(self):
        runtime = self.tmp/"state"
        with state.supervise(runtime):
            self.cli(REQUEST, runtime=runtime, code="busy")
            with self.assertRaisesRegex(a.Denied, "busy"):
                state.inspect(runtime, reset="stale")
        # Exit without unwinding, as in a lost host, without raising a signal.
        script = "import os,sys\nfrom core.guard_state import supervise\nwith supervise(sys.argv[1]): os._exit(17)"
        child = subprocess.run([sys.executable,"-B","-S","-c",script,runtime], cwd=g.ROOT, timeout=15)
        self.assertEqual(child.returncode, 17)
        stale = state.inspect(runtime)
        self.assertEqual(stale["state"], "running")
        self.cli(REQUEST, runtime=runtime, code="stopped")
        cmd = [sys.executable,"-B","-S","-m","core.guard_state","--state-dir",runtime,"--reset",stale["incident"]]
        reset = subprocess.run(cmd, cwd=g.ROOT, timeout=15, capture_output=True, check=True)
        self.assertEqual(json.loads(reset.stdout)["reason"], "reset")
        with self.assertRaisesRegex(a.Denied, "timeout"), state.supervise(runtime):
            raise a.Denied("timeout")
        with self.assertRaisesRegex(a.Denied, "stopped"):
            state.inspect(runtime, reset=stale["incident"])
        self.assertEqual(state.inspect(runtime)["reason"], "timeout")

    def test_guard_state_is_private_and_fail_closed(self):
        runtime = self.tmp/"state"
        runtime.mkdir(mode=0o700)
        target = runtime/state.FILE
        target.symlink_to(self.key)
        key = self.key.read_bytes()
        with self.assertRaises(OSError), state.supervise(runtime):
            self.fail("followed state symlink")
        self.assertEqual(self.key.read_bytes(), key)
        target.unlink()
        runtime.chmod(0o755)
        with self.assertRaisesRegex(a.Denied, "isolation"), state.supervise(runtime):
            self.fail("accepted shared state")
        runtime.chmod(0o700)
        target.write_bytes(b"{}")
        target.chmod(0o600)
        with self.assertRaisesRegex(a.Denied, "isolation"), state.supervise(runtime):
            self.fail("accepted broken stop record")
        self.assertEqual(target.read_bytes(), b"{}")
        target.unlink()
        with self.assertRaises(OSError), patch.object(state.os, "replace", side_effect=OSError(MARKER)):
            with state.supervise(runtime):
                self.fail("launched despite recording failure")
        self.assertFalse(list(runtime.iterdir()))

    def test_data_links_drift_and_extra_fields(self):
        link = self.tmp/"link"
        link.symlink_to(self.key)
        with self.assertRaises(OSError):
            a.read_at(self.tmp, "link")
        link.unlink()
        link.symlink_to(g.ROOT, target_is_directory=True)
        with self.assertRaises(OSError):
            a.read_at(self.tmp, "link/examples/tasks/schedule.json")
        grant = self.policy["cases"]["schedule"]
        with patch.dict(grant["task"], sha256="f"*64):
            self.cli(REQUEST, code="binding")
        self.cli(REQUEST, pin="0"*64, code="baseline")
        self.key.chmod(0o644)
        self.cli(REQUEST, code="key")
        self.key.chmod(0o600)
        self.modified("instance", raw(dict(n=1,p=[1],private=MARKER)))
        self.cli(REQUEST, root=self.tmp, code="fields")

    def modified(self, role, content):
        grant = self.policy["cases"]["schedule"]
        task, changes, files = a.snapshot(g.ROOT, grant)
        manifest = json.loads(task)
        ref = manifest["imports"][role]
        files[ref["path"]] = content
        ref["sha256"] = sha256(content).hexdigest()
        task = raw(manifest)
        grant["task"]["sha256"] = sha256(task).hexdigest()
        files.update({grant["task"]["path"]:task, grant["changes"]["path"]:changes})
        for name, data in files.items():
            target = self.tmp/name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)

    def test_redacted_worker_failure(self):
        self.cli(dict(REQUEST, payload=MARKER), code="request")
        self.modified("program", MARKER.encode())
        first = self.cli(REQUEST, root=self.tmp, code="worker")
        again = self.cli(REQUEST, root=self.tmp, code="worker")
        self.assertEqual(first["request_ref"], again["request_ref"])

    def test_receipt_cold_replay(self):
        for case in ("schedule", "pack"):
            with self.subTest(case=case):
                req = dict(REQUEST, case=case)
                original = self.cli(req)
                self.assertEqual(original["status"], "verified")
                replay = self.cli(dict(req, operation="replay", expect=original["evidence"]))
                self.assertEqual(replay["status"], "replayed")
                for name in ("evidence","case_ref"):
                    self.assertEqual(replay[name], original[name])
                self.assertNotEqual(replay["request_ref"], original["request_ref"])
        self.cli(dict(REQUEST, operation="replay", expect="0"*64), code="replay")
