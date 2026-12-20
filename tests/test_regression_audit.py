"""Durable report replacement, lost-write rejection and external regression anchors."""
from contextlib import ExitStack, redirect_stderr, redirect_stdout
from copy import deepcopy
from hashlib import sha256
from io import StringIO
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from checks import audit_log, m1, regression as reg
from checks.trace import Invalid
from core.math import identity


def denied(number):
    error = PermissionError("locked")
    error.winerror = number
    return error


class PublicationTests(TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.target = Path(temp.name)/"progress.json"
        reg.save(self.target, {"status":"running","count":1})
        self.before = self.target.read_bytes()

    def unchanged(self):
        self.assertEqual(self.target.read_bytes(),self.before)
        self.assertEqual(list(self.target.parent.iterdir()),[self.target])

    def test_retry_replaces_only_complete_json(self):
        original = Path.replace
        for code in (5,32,33):
            data = {"status":"running","count":code}
            def replace(src,dest):
                self.assertEqual(dest.read_bytes(),self.before)
                self.assertEqual(json.loads(src.read_bytes()),data)
                if calls.call_count < 3:
                    raise denied(code)
                return original(src,dest)
            with self.subTest(code=code), patch.object(Path,"replace",autospec=True,side_effect=replace) as calls, \
                    patch.object(reg.time,"sleep") as delay:
                digest = reg.save(self.target,data)
                self.assertEqual(delay.call_count,2)
                self.before = self.target.read_bytes()
                self.assertEqual(sha256(self.before).hexdigest(),digest)
                self.assertEqual(json.loads(self.before),data)
                self.unchanged()

    def test_reader_can_release_during_retry(self):
        # Exercise native sharing on Windows and open-file replacement on POSIX.
        held = self.target.open("rb")
        self.addCleanup(held.close)
        def release(_):
            self.assertEqual(held.read(),self.before)
            held.close()
        with patch.object(reg.time,"sleep",side_effect=release) as delay:
            reg.save(self.target, {"status":"passed"})
        if os.name == "nt":
            self.assertTrue(delay.called)
        else:
            self.assertFalse(delay.called)
            self.assertEqual(held.read(),self.before)
        self.assertEqual(json.loads(self.target.read_bytes()),{"status":"passed"})

    def test_permanent_errors_do_not_replace_or_retry_other_operations(self):
        for error,retries in [(denied(5),len(reg.REPLACE_DELAYS)),(denied(112),0),
                              (PermissionError("acl"),0),(OSError("full"),0)]:
            with self.subTest(error=error), patch.object(Path,"replace",side_effect=error) as call, \
                    patch.object(reg.time,"sleep") as delay, self.assertRaises(OSError):
                reg.save(self.target,{"status":"passed"})
            self.assertEqual(call.call_count,retries+1)
            self.assertEqual(delay.call_count,retries)
            self.unchanged()
        with patch.object(reg.os,"fsync",side_effect=denied(5)), patch.object(reg.time,"sleep") as delay:
            with self.assertRaises(OSError):
                reg.save(self.target,{"status":"passed"})
            delay.assert_not_called()
        self.unchanged()


def success(ids):
    return dict(ran=len(ids),passed=ids,skipped=[],errors=[],unexpected=[],expected_failures=[])


class AuditTests(TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        home = Path(stack.enter_context(TemporaryDirectory()))
        self.output = home/"result.json"
        self.log = home/"ordered.jsonl"
        self.args = ["--by-module","--require-current","--expect","a"*64,
                     "--output",str(self.output),"--audit-log",str(self.log),"--runner-id","b"*64]
        self.inventory = {"tests.one":["tests.one.A.x"],"tests.two":["tests.two.B.y"]}
        self.version = dict(baseline="a"*64, inventory="fixed",docs=identity("m1.docs",{}),
                            toolchain=(reg.ROOT/"formal/lean-toolchain").read_text().strip())
        snapshot = dict(baseline="a"*64,current="fixed",documentation={},status="unchanged",protected=1)
        work = dict(evidence={"P1-01":{}},missing=[],absent=[])
        suites = [(k,c,f,p,1) for k,c,f,p,_ in reg.SUITES]
        pin = (reg.ROOT/"requirements-backend.txt").read_text().strip().split("==")[1]
        for obj,name,value in [(reg,"SUITES",suites),(reg,"sources",{"a":"digest"}),
                               (reg.freeze,"verify",snapshot),(reg.packages,"check",work),
                               (reg,"check_links",[]),(reg,"version",pin)]:
            ctx = patch.object(obj,name,value) if name=="SUITES" else patch.object(obj,name,return_value=value)
            stack.enter_context(ctx)
        def mapping(**kwargs):
            return dict(items={"R01":{"tests":["tests.one.A.x"]}},mapped=1,absent=[],baseline="current")
        for target in (reg,m1.trace):
            stack.enter_context(patch.object(target,"audit",side_effect=mapping))
        self.fail = None
        self.worker = stack.enter_context(patch.object(reg,"invoke",side_effect=self.invoke))
        stack.enter_context(patch.dict(os.environ))

    def invoke(self,cwd,*args,**kwargs):
        if args[0]=="formal/f0.py":
            name = Path(args[1]).stem
            return int(name=="broken"),json.loads((reg.ROOT/f"formal/reports/{name}.json").read_bytes())
        if cwd != ".":
            ids = [cwd+".case"]
            return 0, {cwd:ids} if "--inventory" in args else success(ids)
        if "--inventory" in args:
            return 0,self.inventory
        if args[-1]=="tests.two" and self.fail:
            if self.fail=="timeout":
                raise subprocess.TimeoutExpired("synthetic-secret",1)
            return 0,dict(success([]),ran=1,errors=[["tests.two.B.y","synthetic-secret"]])
        return 0,success(self.inventory[args[-1]])

    def execute(self,exit_code=0):
        with redirect_stdout(StringIO()) as out, redirect_stderr(StringIO()):
            self.assertEqual(reg.main(self.args),exit_code,out.getvalue())
        return json.loads(out.getvalue())

    def verify(self,report,head):
        data = json.dumps(report).encode()
        return m1.check_regression(self.version,data,sha256(data).hexdigest(),journal=(self.log,head))

    def test_report_and_journal_need_separate_pins(self):
        summary = self.execute()
        data = self.output.read_bytes()
        self.assertEqual(summary["sha256"],sha256(data).hexdigest())
        original = json.loads(data)
        audit = self.verify(original,summary["audit_head"])["audit"]
        self.assertEqual(audit_log.review(self.log,audit["head"],"b"*64)["outcome"],"complete")
        self.assertEqual(audit["events"],15)
        self.assertEqual(audit["runner"],"b"*64)
        with self.assertRaises(Invalid):
            m1.check_regression(self.version,data,summary["sha256"])
        with self.assertRaises(Invalid):
            self.verify(original,"0"*64)
        for field in ("runner","run"):
            forged = deepcopy(original)
            forged["audit"][field] = "1"*len(forged["audit"][field])
            with self.assertRaises(Invalid):
                self.verify(forged,summary["audit_head"])
        for field in ("python","platform"):
            with self.assertRaises(Invalid):
                self.verify(dict(original,**{field:"substituted"}),summary["audit_head"])
        with self.assertRaises(Invalid):
            self.verify(dict(original,schema="orproof.regression.v1"),summary["audit_head"])

    def test_no_shortened_swapped_or_extended_log(self):
        summary = self.execute()
        report = json.loads(self.output.read_bytes())
        lines = self.log.read_bytes().splitlines(keepends=True)
        for changed in [lines[:-1],lines[:3]+lines[4:],lines+lines[-1:],
                        lines[:2]+lines[2:4][::-1]+lines[4:],lines[:1]+[b"{}\n"]+lines[2:]]:
            self.log.write_bytes(b"".join(changed))
            with self.assertRaises(Invalid):
                self.verify(report,summary["audit_head"])
        self.log.write_bytes(b"".join(lines))
        forged = deepcopy(report)
        forged["suites"]["main"]["passed"].reverse()
        with self.assertRaises(Invalid):
            self.verify(forged,summary["audit_head"])
        with self.assertRaises(Invalid):
            self.verify(dict(report,discovered=dict(reversed(list(report["discovered"].items())))),
                        summary["audit_head"])

    def test_failed_attempt_is_recorded_and_never_overwritten(self):
        self.fail="test"
        summary = self.execute(1)
        prior = self.log.read_bytes()
        self.assertIn(b'"action":"failed"',prior)
        self.assertNotIn(b"synthetic-secret",prior)
        self.assertNotIn(b"synthetic-secret",json.dumps(summary).encode())
        checked = audit_log.review(self.log,summary["audit_head"],"b"*64)
        self.assertEqual(checked["failed"],["tests.two"])
        self.assertEqual(checked["outcome"],"aborted")
        row = json.loads(self.output.read_bytes())
        self.assertEqual(row["status"],"failed")
        with self.assertRaises(Invalid):
            self.verify(row,summary["audit_head"])
        self.fail=None
        self.worker.reset_mock()
        self.assertFalse(self.execute(1)["published"])
        self.worker.assert_not_called()
        self.assertEqual(self.log.read_bytes(),prior)
        self.assertEqual(json.loads(self.output.read_bytes()),row)

    def test_timeout_preserves_completed_prefix(self):
        self.fail="timeout"
        summary = self.execute(1)
        result = audit_log.review(self.log,summary["audit_head"],"b"*64)
        self.assertEqual((result["last_finished"],result["interrupted"]),("tests.one","tests.two"))
        record = json.loads(self.output.read_bytes())
        self.assertEqual(record["running_module"],"tests.two")
        self.assertEqual(record["suites"]["main"]["passed"],["tests.one.A.x"])
        self.assertEqual(record["status"],"failed")
        self.assertNotIn("synthetic-secret",json.dumps(record))
        log = [json.loads(row) for row in self.log.read_bytes().splitlines()]
        self.assertEqual([e["action"] for e in log],["begin","scope","start","ok","start","aborted"])

    def test_publish_failure_cannot_issue_success(self):
        original = reg._publish
        def stop(draft,path):
            if json.loads(draft.read_bytes())["status"]=="passed":
                raise denied(5)
            original(draft,path)
        with patch.object(reg,"_publish",side_effect=stop):
            verdict = self.execute(1)
        self.assertEqual(verdict["status"],"failed")
        self.assertFalse(verdict["published"])
        self.assertNotIn("sha256",verdict)
        self.assertEqual(json.loads(self.output.read_bytes())["status"],"running")
        self.assertIn(b'"action":"unpublished"',self.log.read_bytes())
        checked = audit_log.review(self.log,verdict["audit_head"],"b"*64)
        self.assertEqual(checked["outcome"],"unpublished")
        self.assertEqual(set(self.output.parent.iterdir()),{self.log,self.output})

    def test_external_review_rejects_wrong_runner_deletion_or_forged_tail(self):
        self.fail = "timeout"
        summary = self.execute(1)
        args = [str(self.log),"--head",summary["audit_head"],"--runner-id","b"*64]
        with redirect_stdout(StringIO()):
            self.assertEqual(audit_log.main(args),1)
            self.assertEqual(audit_log.main(args[:-1]+["d"*64]),2)
        lines = self.log.read_bytes().splitlines(keepends=True)
        for damaged in (lines[:-1],lines[:2]+lines[3:],lines+[lines[-1]],
                        lines[:-1]+[lines[-1].replace(b"aborted",b"complete")],[b"x"*4097],[]):
            self.log.write_bytes(b"".join(damaged))
            with redirect_stdout(StringIO()):
                self.assertEqual(audit_log.main(args),2)

    def test_rejects_shared_path_or_missing_binding_before_dispatch(self):
        args = self.args
        for altered in (args[:-2],args[1:],args[:-1]+["private-name"],
                        [str(self.output) if a==str(self.log) else a for a in args]):
            self.args=altered
            self.assertFalse(self.execute(1)["published"])
        self.worker.assert_not_called()
        self.assertFalse(self.output.exists() or self.log.exists())
