"""A worker crash must not rewrite the completed prefix as a failure at step zero."""
from contextlib import contextmanager
from copy import deepcopy
from subprocess import CompletedProcess, run
import sys
from unittest import TestCase
from unittest.mock import patch

from checks import task_cost as cost
from core.math import identity
from core.wire import REPORT
from tests.test_cost_scans import step as measured
from tests.test_revision import ROOT, example


def request(mode="cold"):
    return dict(root=str(ROOT), manifest=example("schedule"), changes=example("schedule-changes"),
                mode=mode, period_ms=10)


def step(i):
    return dict(measured(), index=i, revision=str(i), task="T", program="P", execution="E", proof="A",
                verdict="proved", toolchain="V")


def wire(row):
    return REPORT.encode(row, "/frame", newline=True)


def stream(req):
    first = cost._frame(cost._start(req), step(0))
    second = cost._frame(first["head"], step(1))
    return wire(first), wire(second), wire(dict(end=2,head=second["head"]))


def response(data, code=0):
    return CompletedProcess([], code, stdout=data, stderr=b"private-error")


class CostPrefix(TestCase):
    def test_process_exit_after_flush_keeps_initial_revision(self):
        req = request()
        code = """
from checks import task_cost
from tests.test_cost_prefix import step
import os
def interrupt(*args,emit,**kwargs):
    emit(step(0))
    os._exit(7)
task_cost.observe = interrupt
task_cost.worker()
"""
        result = run([sys.executable,"-B","-c",code], input=wire(req), cwd=ROOT, capture_output=True)
        self.assertEqual(result.returncode, 7, result.stderr)
        rows, failure = cost.recover(req, result)
        self.assertEqual(rows[0], step(0))
        self.assertEqual((failure["retained"],failure["reason"]), (1,"missing_end"))
        self.assertEqual((rows[1]["index"],rows[1]["stage"]), (1,"worker"))
        self.assertEqual(rows[1]["prefix"], identity("cost-input",[req["manifest"],req["changes"]]))

    def test_torn_or_reordered_frames_never_skip_a_gap(self):
        req = request()
        a,b,end = stream(req)
        self.assertEqual(cost.recover(req,response(a+b+end)), ([step(0),step(1)],None))
        for data,n in ((b+a+end,0),(a+a+b+end,1),(a+b[:-7],1),(a+b[:-1],1),(a+b,2),
                       (a+end,1),(a+b+end+end,2),(a+b+end+b"private-error",2),
                       (a+b.replace(b'"proved"',b'"open"')+end,1),(a+b"\xff\n"+b,1)):
            rows, failure = cost.recover(req, response(data))
            self.assertEqual(failure["retained"], n)
            self.assertEqual(rows[:n], [step(k) for k in range(n)])
            self.assertNotIn("private-error", str((rows,failure)))
            if n < 2:
                self.assertEqual(rows[n]["status"],"failed")
        for change in (dict(mode="incremental"),dict(changes=req["changes"]*2),
                       dict(period_ms=11),dict(manifest=example("pack"))):
            rows, failure = cost.recover(dict(req, **change),response(a+b+end))
            self.assertEqual(failure["retained"],0)

    def test_reframing_does_not_restore_missing_observations(self):
        req = request()
        for edit in (dict(counts={}),dict(memory={}),dict(wall_ns=61),dict(index=False),
                     dict(memory=dict(step(0)["memory"], scans=[]))):
            frame = cost._frame(cost._start(req),dict(step(0), **edit))
            rows, error = cost.recover(req,response(wire(frame)))
            self.assertEqual(error["reason"], "invalid_frame")
            self.assertEqual(rows[0]["stage"], "worker")

    def test_exit_after_end_and_launch_failure_cannot_complete_a_pair(self):
        req = request()
        inc = response(b"".join(stream(request("incremental"))))
        source = dict(baseline="B", current="C", status="unchanged")
        for other,reason in ((response(b"".join(stream(req)), 7),"exit_after_end"),
                             (OSError("private-error"),"launch")):
            with patch.object(cost,"verify",return_value=source), \
                    patch.object(cost.subprocess,"run",side_effect=[inc,other]):
                report = cost.collect(ROOT,req["manifest"],req["changes"],10)
            self.assertEqual(report["status"], "incomplete")
            self.assertEqual(report["worker_failures"]["cold"]["reason"],reason)
            self.assertEqual(report["attempts"]["incremental"], [step(0),step(1)])
            self.assertNotIn("private-error",str(report))

    def test_failed_verification_binds_completed_execution_and_started_calls(self):
        @contextmanager
        def sample(period):
            yield cost.Peak()

        def fail(*args):
            raise RuntimeError("private-error")

        req = request()
        with patch.object(cost,"sample",sample), patch.object(cost.revision,"verifier",return_value=fail):
            failed, = cost.observe(ROOT,req["manifest"],req["changes"],"cold",10)
        self.assertEqual(failed["stage"],"verify")
        self.assertEqual(failed["started"]["box:core.contracts.check.check_exit"],1)
        self.assertEqual(failed["prefix"],identity("cost-input",[req["manifest"],[]]))
        self.assertEqual(len(failed["execution"]),64)
        self.assertNotIn("proof",failed)
        self.assertNotIn("private-error",str(failed))
        for altered in (False, True):
            row = deepcopy(failed)
            if altered:
                row["prefix"] = "0"*64
            frame = cost._frame(cost._start(req),row)
            data = wire(frame)+wire(dict(end=1,head=frame["head"]))
            rows, error = cost.recover(req,response(data))
            if altered:
                self.assertEqual(error["retained"], 0)
            else:
                self.assertEqual((rows,error),([failed],None))
