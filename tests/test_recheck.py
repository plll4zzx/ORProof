"""Incremental authority belongs to live, audited modules and never to the journal."""
from contextlib import closing
from copy import deepcopy
import json
from pathlib import Path
import sqlite3
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.agent import Workspace
from core.agent_worker import bind
from core.math import Diagnostic, load
from core.recheck import Review
from core.synthesis.inspection import score_space
from formal.incremental import Modules
from frontends.program_text import parse
from library import performance
from library.schedule_search import parameter_patch, schedule_space
from tests.test_agent import message, submit, undo
from tests.test_synthesis import EX, ROOT, SCAN, SEED

TEXT = (EX/"program/increments.orp").read_text(encoding="utf8")
SPEC = dict(problem=load(EX/"step_capacity.json"), contract=load(EX/"contracts/family_optimal.json"),
            analysis=load(EX/"analysis/increments.json"), data=[dict(capacity=4)])
JOBS = dict(problem=load(EX/"two_machines.json"), contract=load(EX/"analysis/b01.json"),
            analysis=load(EX/"analysis/offline.json"), data=[load(EX/"analysis/bad_order.json")])


def scalar(spec=SPEC, text=TEXT):
    task, _ = bind(spec)
    return score_space(task, parse(text)[0])


def schedule(**options):
    task, _ = bind(JOBS)
    review = Review(JOBS, Modules(performance.generate, "ORProof.Performance"))
    return Workspace(schedule_space(task, SEED), review=review, **options)


def check(host, current, **options):
    result = host.handle(message("check", revision=current["head"], **options))
    if result["status"] != "ok":
        raise AssertionError(result)
    return result["result"]


def prefer(start, value):
    return submit(start, dict(op="fill", node="score.3", expression=value))


class Recheck(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.baseline = Review(SPEC, Modules())
        first = scalar()
        cls.initial = cls.baseline.check(first.task, first.seed, [], {})

    def test_score_rebind_and_cold_agree(self):
        s = scalar()
        initial = self.initial
        self.assertEqual(initial["status"], "proved")
        start = Workspace(s).handle(message("inspect"))
        request = prefer(start, ["-", 2, "delta"])
        child = s.apply(s.seed, request["patch"])
        result = deepcopy(self.baseline).check(s.task, child, [], dict(mode="audit"))
        self.assertEqual(result["audit"]["status"], "equal")
        self.assertEqual(result["changes"]["rebound"], sorted(g["name"] for g in result["proof"]["goals"]))
        self.assertEqual(result["status"], "proved")
        self.assertEqual(result["proof"]["reused_from"], initial["program"])
        self.assertNotEqual(result["proof"]["graph"], initial["proof"]["graph"])
        self.assertEqual(result["proof"]["receipt"], initial["proof"]["receipt"])
        self.assertNotEqual(result["proof"]["scores"], initial["proof"]["scores"])
        self.assertFalse(result["proof"]["scores"][0]["reused"])
        self.assertEqual(initial["cases"][0]["default"]["actions"], [1, 1])
        self.assertEqual(result["cases"][0]["default"]["actions"], [2])
        self.assertNotEqual(result["cases"][0]["digest"], initial["cases"][0]["digest"])
        hot, cold = result["resources"], result["audit"]["cold"]["resources"]
        self.assertEqual((hot["kernel_calls"], cold["kernel_calls"], hot["reused"]), (0, 1, 7))
        for metrics in (hot, cold):
            self.assertEqual((metrics["goals"], metrics["paths"]), (7, 2))
            self.assertGreater(metrics["peak_worker_bytes"], 0)
            self.assertGreater(metrics["elapsed_ns"], metrics["worker_ns"])

    def test_task_and_rule_invalidation_against_cold(self):
        for change in ("direction", "scope", "assumptions", "actions", "guarantees", "trust", "rules"):
            with self.subTest(change=change):
                spec = deepcopy(SPEC)
                rules = []
                if change == "direction":
                    spec["problem"]["direction"] = "minimize"
                elif change == "assumptions":
                    spec["problem"]["assumptions"] = [["<=", 1, "capacity"]]
                elif change == "scope":
                    spec["contract"]["scope"] = "instance"
                elif change == "actions":
                    spec["contract"]["actions"] = "fixed"
                elif change == "guarantees":
                    spec["contract"]["guarantees"] = [dict(kind="ratio", amount=2, reference="optimum")]
                elif change == "trust":
                    spec["analysis"]["trust"] = "exact_finite"
                else:
                    rules = [dict(name="test", version="2")]
                new = scalar(spec)
                # Exercise even a cache carried across a host policy change.
                engine = deepcopy(self.baseline)
                engine.spec = spec
                result = engine.check(new.task, new.seed, rules, dict(mode="audit"))
                self.assertEqual(result["audit"]["status"], "equal")
                self.assertEqual(result["resources"]["reused"], 0)
                if change in ("scope", "actions", "guarantees", "trust"):
                    self.assertEqual(result["status"], "open")
                    self.assertEqual(len(result["changes"]["removed"]), 7)
                else:
                    self.assertEqual(result["resources"]["kernel_calls"], 1)
                    self.assertNotEqual(result["proof"]["key"], self.initial["proof"]["key"])
                    self.assertEqual(result["status"], "refuted" if change == "direction" else "proved")

    def test_changed_guard_or_partial_score_never_borrows_theorem(self):
        s = scalar(text=TEXT.replace("1 <= delta", "3 <= delta"))
        failed = deepcopy(self.baseline).check(s.task, s.seed, [], dict(mode="audit"))
        self.assertIn("enabledOK", failed["proof"]["failed"])
        self.assertEqual(failed["resources"]["kernel_calls"], 1)
        start = scalar()
        key, = start.slots
        partial = start.apply(start.seed, dict(schema="orproof.patch.v1", task=start.task.id,
                              base=start.seed.id, edits=[dict(op="fill", node=key, expression=["ceil_div", 1, 0])]))
        rejected = deepcopy(self.baseline).check(start.task, partial, [], dict(mode="audit"))
        self.assertEqual(rejected["proof"]["reason"], "unsupported")
        for result, code in ((failed, "E_NO_ACTION"), (rejected, "E_ZERO")):
            self.assertEqual(result["status"], "incomplete")
            self.assertEqual(result["audit"]["status"], "inconclusive")
            self.assertEqual(result["audit"]["differences"], [])
            self.assertEqual(result["cases"][0]["witness"]["diagnostic"]["code"], code)
            self.assertNotIn("reused_from", result["proof"])

    def test_timeout_and_toolchain_mismatch_do_not_authorize_reuse(self):
        s = scalar()
        prover = Modules()
        with patch("formal.loops.build", side_effect=subprocess.TimeoutExpired("lake", 2)):
            result = prover.check(s.seed.program, s.task, [], cold=False, budget=1)
            self.assertEqual(result["status"], "unknown")
        self.assertEqual(prover.check(s.seed.program, s.task, [], cold=False, budget=0)["reason"], "budget")
        with patch("formal.incremental._current_version", return_value="other"):
            result = deepcopy(self.baseline).prover.check(s.seed.program, s.task, [], cold=False, budget=0)
            self.assertEqual(result["reason"], "budget")

    def test_cold_audit_blocks_divergent_results(self):
        s = scalar()
        engine = deepcopy(self.baseline)
        original = engine._run

        def diverge(*args):
            result = original(*args)
            if args[-1]:
                result["cases"][0]["default"]["actions"] = []
            return result

        with patch.object(engine, "_run", side_effect=diverge):
            result = engine.check(s.task, s.seed, [], dict(mode="audit"))
        self.assertEqual(result["status"], "conflict")
        self.assertEqual(result["audit"]["differences"], ["cases"])
        self.assertEqual(engine.prover.check(s.seed.program, s.task, [], cold=False, budget=0)["reason"], "budget")

    def test_regression_inputs_follow_actual_revision(self):
        host = schedule()
        start = host.handle(message("inspect"))
        failed = check(host, start)
        self.assertEqual(failed["status"], "refuted")
        witness = failed["cases"][0]["witness"]
        self.assertEqual(witness["actions"], [0, 1, 0])
        self.assertEqual(witness["exit"]["objective"], 3)
        self.assertEqual(witness["source"], "/body/6")
        first = host.handle(submit(start, *SCAN["edits"]))
        space = schedule_space(bind(JOBS)[0], SEED)
        fixed = parameter_patch(space, space.apply(space.seed, SCAN), dict(rat=[2, 3]))
        current = host.handle(message("apply", cursor=first["cursor"], patch=fixed.patch))
        verified = check(host, current)
        self.assertEqual(verified["status"], "proved")
        self.assertEqual(verified["proof"]["root"], "checkedPerformance")
        goal = verified["proof"]["goals"][-1]
        detail = host.handle(message("explain", revision=current["head"], goal=goal["id"]))
        self.assertEqual(detail["result"]["goal"], goal)
        self.assertEqual(detail["result"]["check"], verified["index"])
        self.assertEqual(verified["regression"], [dict(instance=failed["cases"][0]["instance"],
                                                      status="instance_checked")])
        self.assertEqual(verified["cases"][0]["paths"], 2)
        self.assertNotIn("witness", verified["cases"][0])
        self.assertEqual(host.handle(message("report", index=0))["result"], failed)
        self.assertEqual(check(host, start)["status"], "refuted")

    def test_partial_worker_or_module_budget_stays_pending(self):
        host = Workspace(scalar(), review=Review(SPEC, Modules()), checks=4)
        start = host.handle(message("inspect"))
        for limits, reason in ((dict(wall_ms=0), "timeout"), (dict(memory_bytes=1), "memory_limit")):
            result = check(host, start, limits=dict(limits, modules=0))
            self.assertEqual(result["status"], "incomplete")
            self.assertEqual(result["resources"]["interruption"], reason)
            self.assertTrue(any(row["kind"] == "unvisited" for row in result["pending"]))
        partial = check(host, start, limits=dict(paths=1, modules=0))
        self.assertEqual(partial["status"], "incomplete")
        self.assertTrue(partial["cases"][0]["frontier"])
        no_proof = check(host, start, mode="audit", limits=dict(modules=0))
        self.assertEqual(no_proof["audit"]["status"], "inconclusive")
        self.assertEqual(no_proof["proof"]["status"], "unknown")
        blocked = host.handle(message("check", revision=start["head"]))
        self.assertEqual(blocked["result"]["diagnostic"]["code"], "E_BUDGET")

    def test_limits_cannot_expand_or_change_checks(self):
        host = Workspace(scalar(), review=Review(SPEC, Modules()))
        head = host.handle(message("inspect"))["head"]
        for limits in ({"modules": 2}, {"fuel": True}, {"wall_ms": -1}, {"paths": 0}, {"trust": "skip"}):
            result = host.handle(message("check", revision=head, limits=limits))
            self.assertEqual(result["result"]["diagnostic"]["code"], "E_BUDGET")
        self.assertEqual(host.handle(message("history"))["result"]["checks"], [])

    def test_inconclusive_audit_preserves_valid_prior_receipt(self):
        engine = deepcopy(self.baseline)
        s = scalar()
        report = engine.check(s.task, s.seed, [], dict(mode="audit", limits=dict(modules=0)))
        self.assertEqual(report["audit"]["status"], "inconclusive")
        self.assertEqual(report["status"], "incomplete")
        self.assertEqual(report["audit"]["cold"]["proof"]["reason"], "budget")
        again = engine.check(s.task, s.seed, [], dict(limits=dict(modules=0)))
        self.assertEqual(again["status"], "proved")
        self.assertEqual(again["resources"]["reused"], 7)


class JournalTests(TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.path = Path(folder.name)/"agent.sqlite"

    def test_reopen_ignores_verdict_and_rechecks_with_fresh_session(self):
        host = schedule(state=self.path)
        start = host.handle(message("inspect"))
        child = host.handle(submit(start, *SCAN["edits"]))
        restored = host.handle(undo(child))
        check(host, restored)
        with closing(sqlite3.connect(self.path)) as db, db:
            db.execute("UPDATE events SET result=? WHERE seq=3", (json.dumps(dict(status="proved")),))
        again = schedule(state=self.path)
        result = again.handle(message("report", index=0))
        self.assertEqual(result["result"]["status"], "refuted")
        self.assertEqual(result["head"], restored["head"])
        self.assertNotEqual(result["cursor"], restored["cursor"])
        self.assertEqual(again.handle(message("inspect", revision=child["head"]))["status"], "ok")
        self.assertEqual(again.handle(submit(restored, *SCAN["edits"]))["status"], "rejected")
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            schedule(state=self.path, rules=["other"])

    def test_changed_transition_rejected(self):
        host = schedule(state=self.path)
        child = host.handle(submit(host.handle(message("inspect")), *SCAN["edits"]))
        self.assertEqual(child["status"], "ok")
        with closing(sqlite3.connect(self.path)) as db, db:
            db.execute("UPDATE events SET head='forged'")
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            schedule(state=self.path)

    def test_restore_replays_lean_and_withholds_unavailable_proof(self):
        def reopen():
            return Workspace(scalar(), state=self.path, review=Review(SPEC, Modules()))

        first = reopen()
        row = check(first, first.handle(message("inspect")))
        self.assertEqual(row["status"], "proved")
        with patch("formal.loops.build", side_effect=subprocess.TimeoutExpired("lake", 2)) as backend:
            second = reopen()
            backend.assert_called_once()
        replayed = second.handle(message("report", index=0))["result"]
        self.assertEqual(replayed["status"], "unknown")
        self.assertEqual(replayed["resources"]["reused"], 0)
        self.assertEqual(replayed["proof"]["reason"], "backend_timeout")

    def test_competing_journal_writers_do_not_commit_in_memory(self):
        left, right = schedule(state=self.path), schedule(state=self.path)
        a, b = [w.handle(message("inspect")) for w in (left, right)]
        self.assertEqual(left.handle(submit(a, *SCAN["edits"]))["status"], "ok")
        lost = right.handle(submit(b, *SCAN["edits"]))
        self.assertEqual(lost["result"]["diagnostic"]["code"], "E_STALE")
        self.assertEqual(lost["head"], b["head"])
        self.assertEqual(lost["remaining"], b["remaining"])

    def test_cross_process_replay_runs_checker(self):
        command = [sys.executable, "-B", "-m", "frontends.agent", "--state", str(self.path)]
        first = schedule().handle(message("inspect"))["head"]
        for req in (message("check", revision=first), message("report", index=0)):
            proc = subprocess.run(command, input=json.dumps(req)+"\n", capture_output=True,
                                  cwd=ROOT, text=True, check=True, timeout=45)
            result = json.loads(proc.stdout)
            self.assertEqual(result["result"]["status"], "refuted")
            self.assertGreater(result["result"]["resources"]["worker_ns"], 0)
