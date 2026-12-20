"""P6-03. Repairs cross a protocol, an interruption and a new host process."""
from contextlib import closing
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
from core.math import Diagnostic
from core.recheck import Review
from core.synthesis.inspection import score_space
from examples.agent.repair import Blocked, propose
from formal.incremental import Modules
from frontends.program_text import parse
from tests.test_agent import message, submit
from tests.test_recheck import SPEC, check
from tests.test_synthesis import EX, ROOT

BROKEN = (EX/"agent/stalled.orp").read_text(encoding="utf8")


def host(text=BROKEN, guards=True, **options):
    task, _ = bind(SPEC)
    space = score_space(task, parse(text)[0], guards=guards)
    return Workspace(space, review=Review(SPEC, Modules()), **options)


def inspect(w):
    return w.handle(message("inspect"))


def diagnose(w, start):
    return check(w, start, limits=dict(modules=0))["diagnostics"][0]


def continuation(start, prior, **options):
    return message("resume", cursor=start["cursor"], ticket=prior["ticket"], **options)


class Repair(TestCase):
    def rejected(self, reply, code):
        self.assertEqual(reply["status"], "rejected")
        self.assertEqual(reply["result"]["diagnostic"]["code"], code)

    def test_local_rank_failure_has_trace_context_and_blocked_parent(self):
        w = host()
        start = inspect(w)
        issue = diagnose(w, start)
        source = start["result"]
        targets = {g["kind"]: g for g in source["goals"]}
        self.assertEqual(issue["scope"], "single_execution")
        self.assertEqual(issue["goal"], targets["rank_decrease"]["id"])
        self.assertEqual(issue["blocked"], [targets["termination"]["id"]])
        self.assertEqual(issue["source"], "/body/2/3")
        self.assertEqual(issue["code"], "E_DECREASE")
        self.assertEqual((issue["facts"]["rank_before"], issue["facts"]["rank_after"]), (7, 7))
        self.assertEqual(issue["witness"], dict(kind="reachable", inputs=dict(capacity=4), actions=[0]))
        self.assertEqual(issue["facts"]["choices"][0]["allowed"], [0, 1, 2])
        self.assertEqual(issue["editable"], ["guard.3"])
        self.assertEqual(targets["guard_domain"]["sites"], issue["editable"])
        self.assertEqual(targets["score_domain"]["sites"], ["score.3"])
        detail = w.handle(message("explain", revision=start["head"], index=0, goal=issue["goal"]))
        self.assertEqual(detail["result"]["diagnostics"], [issue])
        self.assertTrue(detail["result"]["pending"])

    def test_guard_opt_in_and_type_boundary(self):
        for w in (host(guards=False), host(writable=["score.3"])):
            start = inspect(w)
            issue = diagnose(w, start)
            self.assertEqual(issue["editable"], [])
            with self.assertRaisesRegex(Blocked, "E_PERMISSION"):
                propose(issue, start["result"]["sites"])
            self.rejected(w.handle(submit(start, dict(op="fill", node="guard.3", expression=True))), "E_PERMISSION")
        w = host()
        start = inspect(w)
        issue = diagnose(w, start)
        edit = propose(issue, start["result"]["sites"])
        bad = w.handle(submit(start, dict(edit, expression=1)))
        self.rejected(bad, "E_TYPE")
        self.assertEqual(bad["result"]["diagnostic"]["pointer"], "/patch/edits/0/expression")
        self.assertEqual(bad["cursor"], start["cursor"])

    def test_replay_is_bound_to_exact_witness_and_revision(self):
        w = host()
        start = inspect(w)
        issue = diagnose(w, start)
        ref = issue["replay"]
        replayed = w.handle(message("replay", **ref))["result"]
        self.assertEqual(replayed["trace"]["digest"], ref["digest"])
        self.assertEqual(replayed["trace"]["actions"], [0])
        changed = w.handle(submit(start, propose(issue, start["result"]["sites"])))
        with patch("core.recheck.isolated.run", side_effect=AssertionError):
            for change, code in ((dict(case=True), "E_INDEX"), (dict(index=-1), "E_INDEX"),
                                 (dict(revision=changed["head"]), "E_SCOPE"), (dict(digest="other"), "E_EVIDENCE")):
                self.rejected(w.handle(message("replay", **dict(ref, **change))), code)
        self.assertEqual(w.handle(message("replay", **ref))["head"], changed["head"])

    def test_action_name_and_block_are_derived_from_the_report(self):
        text = BROKEN.replace("increment", "stride").replace("state used", "state unused = 1\n  state used")
        w = host(text)
        start = inspect(w)
        issue = diagnose(w, start)
        edit = propose(issue, start["result"]["sites"])
        self.assertEqual(edit["node"], "guard.4")
        self.assertIn("stride", str(edit["expression"]))
        changed = w.handle(submit(start, edit))
        result = check(w, changed, limits=dict(modules=0))
        self.assertEqual(result["cases"][0]["status"], "instance_checked")
        self.assertNotEqual(result["status"], "proved")

    def test_excluding_an_action_is_not_a_proof(self):
        w = host()
        start = inspect(w)
        edit = dict(op="fill", node="guard.3", expression=False)
        changed = w.handle(submit(start, edit))
        failure = diagnose(w, changed)
        self.assertEqual(failure["code"], "E_NO_ACTION")
        self.assertEqual(failure["editable"], ["guard.3"])
        self.assertEqual(failure["kind"], "progress_or_fallback")
        with self.assertRaisesRegex(Blocked, "E_GOAL"):
            propose(failure, start["result"]["sites"])

    def test_ticket_cannot_change_scope_or_limits_or_be_reused(self):
        w = host()
        start = inspect(w)
        prior = check(w, start, limits=dict(wall_ms=0, modules=0))
        cmd = continuation(start, prior, limits=dict(wall_ms=0, modules=0))
        with patch("core.recheck.isolated.run", side_effect=AssertionError):
            for change, code in ((dict(task="other"), "E_SCOPE"), (dict(workspace="other"), "E_SCOPE"),
                                 (dict(revision="other"), "E_EVIDENCE"), (dict(mode="cold"), "E_EVIDENCE"),
                                 (dict(limits={}), "E_EVIDENCE"), (dict(id="forged"), "E_EVIDENCE")):
                altered = dict(cmd, ticket=dict(cmd["ticket"], **change))
                self.rejected(w.handle(altered), code)
            self.rejected(w.handle(dict(cmd, limits=dict(modules=2))), "E_BUDGET")
            self.rejected(w.handle(dict(cmd, cursor="stale")), "E_STALE")
        accepted = w.handle(cmd)
        self.assertEqual(accepted["result"]["resumed_from"], 0)
        self.assertEqual(accepted["result"]["ticket"]["index"], 1)
        self.rejected(w.handle(cmd), "E_STALE")

    def test_new_head_does_not_inherit_ticket(self):
        w = host()
        start = inspect(w)
        first = check(w, start, limits=dict(modules=0))
        issue = first["diagnostics"][0]
        child = w.handle(submit(start, propose(issue, start["result"]["sites"])))
        self.rejected(w.handle(continuation(child, first)), "E_SCOPE")
        self.assertEqual(len(w.handle(message("history"))["result"]["checks"]), 1)

    def test_total_check_budget_survives_restart(self):
        with TemporaryDirectory() as folder:
            path = Path(folder)/"state.sqlite"
            first = host(state=path, checks=1)
            row = check(first, inspect(first), limits=dict(modules=0))
            again = host(state=path, checks=1)
            request = continuation(inspect(again), row)
            self.rejected(again.handle(request), "E_BUDGET")
            self.assertEqual(again.handle(message("report", index=0))["result"]["pending"], row["pending"])
            with patch("core.recheck.isolated.run", side_effect=AssertionError):
                with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                    host(state=path, checks=2)
                with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                    host(state=path, checks=1, text=BROKEN.replace("used", "stored"))

    def test_replay_resume_chain_ignores_stored_success(self):
        with TemporaryDirectory() as folder:
            path = Path(folder)/"state.sqlite"
            first = host(state=path)
            start = inspect(first)
            a = check(first, start, limits=dict(wall_ms=0, modules=0))
            b = first.handle(continuation(start, a, limits=dict(modules=0)))["result"]
            with closing(sqlite3.connect(path)) as db, db:
                db.execute("UPDATE events SET result='{\"status\":\"proved\"}'")
            again = host(state=path)
            restored = again.handle(message("report", index=1))["result"]
            self.assertEqual(restored["ticket"], b["ticket"])
            self.assertEqual(restored["diagnostics"][0]["code"], "E_DECREASE")
            self.assertEqual(restored["resumed_from"], 0)
            self.rejected(again.handle(continuation(start, b)), "E_STALE")

    def test_replaying_witness_consumes_host_budget_across_processes(self):
        with TemporaryDirectory() as folder:
            path = Path(folder)/"state.sqlite"
            first = host(state=path, checks=2)
            issue = diagnose(first, inspect(first))
            command = message("replay", **issue["replay"])
            self.assertEqual(first.handle(command)["remaining"]["checks"], 0)
            second = host(state=path, checks=2)
            replay, = second.handle(message("history"))["result"]["replays"]
            self.assertEqual(replay["result"]["trace"]["digest"], issue["replay"]["digest"])
            self.rejected(second.handle(command), "E_BUDGET")

    def test_json_only_repair_split_run(self):
        with TemporaryDirectory() as folder:
            path = Path(folder)/"study.sqlite"
            command = [sys.executable, "-B", "examples/agent/repair.py", "--state", str(path)]

            def invoke(flag):
                proc = subprocess.run([*command, flag], capture_output=True, cwd=ROOT, text=True, timeout=160)
                self.assertEqual(proc.returncode, 0, proc.stderr+proc.stdout[-400:])
                return json.loads(proc.stdout)

            first = invoke("--pause")
            self.assertEqual(first["status"], "paused")
            self.assertIn("decreaseOK", first["before"]["proof"]["failed"])
            self.assertEqual(first["replay"]["status"], "replayed")
            self.assertEqual(first["restored"], first["before"]["revision"])
            self.assertEqual(first["paused"]["cases"][0]["frontier"], [[2]])
            self.assertEqual(first["paused"]["proof"]["reason"], "budget")
            final = invoke("--resume")
            self.assertEqual(final["status"], "verified")
            after = final["after"]
            self.assertEqual(after["resumed_from"], first["paused"]["index"])
            self.assertEqual(after["revision"], first["paused"]["revision"])
            self.assertEqual(after["status"], "proved")
            self.assertEqual(after["audit"]["status"], "equal")
            self.assertEqual(after["cases"][0]["paths"], 2)
            self.assertEqual(after["regression"][0]["status"], "instance_checked")
            self.assertEqual(after["trust"]["implementation_refinement"], "open")
            self.assertIn("checkedLoop", after["trust"]["axioms"])
            self.assertIsNone(after["ticket"])
            self.assertEqual(final["comparison"]["checks"]["indices"], [0, 2])
            change, = final["comparison"]["checks"]["cases"]
            self.assertEqual((change["before"], change["after"]), ("execution_error", "instance_checked"))
