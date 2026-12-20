"""P6-04. The protocol may select evidence but cannot assert a bound."""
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
from formal.incremental import Modules
from frontends.schedule_research import ScheduleResearch
from library import performance
from library.schedule_search import schedule_space
from tests.test_agent import message, score, submit
from tests.test_recheck import JOBS
from tests.test_synthesis import EX, ROOT, SCAN, SEED

SUSPECT = load(EX/"analysis/suspect.json")
EQUAL = load(EX/"analysis/three_equal.json")
BAD = load(EX/"analysis/bad_order.json")
PAIR = dict(name="pair", terms=dict(base=2, q=1, z=-2), constant=0, origin=dict(rule="add"))
WEIGHTS = dict(left=1, right=1, work=1)


def host(spec=JOBS, **options):
    task, _ = bind(spec)
    review = Review(spec, Modules(performance.generate, "ORProof.Performance"))
    return Workspace(schedule_space(task, SEED), review=review, analysis=ScheduleResearch(review), **options)


def ask(w, op, **args):
    state = w.handle(message("inspect"))
    if op in ("resume", "apply"):
        args.setdefault("cursor", state["cursor"])
    elif op not in ("history", "research_report"):
        args.setdefault("revision", state["head"])
    return w.handle(message(op, **args))


def send(w, op, **args):
    reply = ask(w, op, **args)
    if reply["status"] != "ok":
        raise AssertionError(str(reply["result"])[:700])
    return reply["result"]


def candidate(w):
    send(w, "apply", patch=SCAN)
    proposal = send(w, "derive", target=0, unknown="t", limits=dict(modules=0))
    send(w, "apply", patch=proposal["patch"])
    return send(w, "analyze", limits=dict(modules=0))


def pair(upper, lower):
    return dict(upper=upper["ref"], lower=lower["ref"], algorithm_class=upper["scope"]["algorithm_class"],
                reference=upper["scope"]["reference"])


class Research(TestCase):
    def reject(self, w, code, op, **args):
        before = w.handle(message("inspect"))
        reply = ask(w, op, **args)
        self.assertEqual(reply["status"], "rejected")
        self.assertEqual(reply["result"]["diagnostic"]["code"], code)
        for k in ("remaining", "cursor", "head"):
            self.assertEqual(reply[k], before[k])

    def test_search_screen_is_not_a_proof_or_a_write(self):
        w = host()
        initial = w.handle(message("inspect"))
        pending = send(w, "synthesize", patches=[SCAN], limits=dict(candidates=1))
        self.assertEqual(pending["status"], "paused")
        self.assertEqual(pending["checkpoint"]["spent"], 1)
        self.assertTrue(pending["pending"])
        done = send(w, "resume", ticket=pending["ticket"])
        self.assertEqual(done["family"], "open")
        records = done["checkpoint"]["records"]
        self.assertEqual([r["status"] for r in records], ["refuted", "refuted", "screened"])
        self.assertEqual(records[0], pending["checkpoint"]["records"][0])
        self.assertEqual(initial["head"], w.handle(message("inspect"))["head"])
        self.reject(w, "E_STALE", "resume", ticket=pending["ticket"])

    def test_search_permissions_and_worker_interruptions(self):
        limited = host(writable=["preference"])
        self.reject(limited, "E_PERMISSION", "synthesize", patches=[SCAN])
        scores = send(limited, "synthesize", patches=[dict(SCAN, edits=[score(0)])])
        self.assertEqual(scores["checkpoint"]["spent"], 2)
        w = host()
        self.reject(w, "E_BUDGET", "synthesize", patches=[SCAN], limits=dict(candidates=33))
        for limits, reason in ((dict(wall_ms=0), "timeout"), (dict(memory_bytes=1), "memory_limit")):
            row = send(w, "synthesize", patches=[SCAN], limits=limits)
            self.assertEqual(row["resources"]["interruption"], reason)
            self.assertTrue(row["ticket"])
            self.assertEqual(row["pending"], ["synthesize"])
        send(w, "apply", patch=SCAN)
        self.reject(w, "E_SCOPE", "synthesize", patches=[SCAN])

    def test_failed_projection_keeps_the_actual_program_open(self):
        w = host()
        send(w, "apply", patch=SCAN)
        base = send(w, "analyze")
        self.assertEqual(base["status"], "open")
        self.assertEqual(base["diagnostic"]["code"], "E_COMBINATION")
        self.assertIsNone(base["program_upper"])
        self.assertIn("transfer", base["pending"])
        self.assertEqual(len(base["abstraction"]["branches"]), 6)
        request = dict(parent=base["ref"], point=SUSPECT)
        attempt = send(w, "concretize", **request, inputs=EQUAL)
        self.assertEqual(attempt["status"], "needs_concretization")
        self.assertFalse(attempt["observation"]["counterexample"])
        self.assertIsNone(attempt["ticket"])
        paused = send(w, "concretize", **request, limits=dict(fuel=1))
        self.assertEqual(paused["pending"], ["concrete_replay"])
        actual = send(w, "resume", ticket=paused["ticket"])
        self.assertEqual(actual["status"], "counterexample")
        self.assertEqual(actual["replay"]["certificate"]["inputs"], BAD)
        self.assertEqual(actual["replay"]["scope"], "single_execution")
        self.assertEqual(actual["replay"]["family"], "open")

    def test_target_is_owned_by_the_host(self):
        w = host()
        send(w, "apply", patch=SCAN)
        for target, unknown in ((False, "t"), (1, "t"), (0, "new_guarantee")):
            self.reject(w, "E_SCOPE", "derive", target=target, unknown=unknown)
        low = send(w, "derive", target=0, unknown="t", limits=dict(limit=1))
        self.assertIn("project", low["pending"])
        result = send(w, "resume", ticket=low["ticket"], limits=dict(modules=0))
        self.assertEqual(result["parameter"], {"rat": [2, 3]})
        self.assertEqual(result["direction"], "sufficient")
        self.assertEqual(result["program_theorem"], "open")
        self.assertEqual(result["pending"], ["envelope"])

    def test_child_requires_a_checked_consequence_and_fresh_bounds(self):
        w = host()
        base = candidate(w)
        request = dict(parent=base["ref"], branch="small", weights=WEIGHTS)
        for row, code in ((dict(PAIR, origin={}), "E_ORIGIN"), (dict(PAIR, constant=-1), "E_COMBINATION")):
            self.reject(w, code, "refine", **request, row=row)
        self.reject(w, "E_SIGN", "refine", **dict(request, weights=dict(WEIGHTS, left=-1)), row=PAIR)
        child = send(w, "refine", **request, row=PAIR)
        self.assertNotEqual(base["model"], child["model"])
        self.assertEqual(child["refinements"][0]["model"], base["model"])
        self.assertEqual(child["affected"], ["small"])
        self.assertIsNone(child["program_upper"])
        self.reject(w, "E_SCOPE", "analyze", parent=child["ref"], certificate=base["certificate"])
        self.reject(w, "E_REGION", "concretize", parent=child["ref"], point=SUSPECT)
        cert = base["certificate"]
        cert["bounds"]["small"]["multipliers"]["work"] = 0
        self.reject(w, "E_COMBINATION", "analyze", certificate=cert)
        original = send(w, "research_report", ref=base["ref"])
        self.assertNotEqual(original["certificate"], cert)

    def test_model_and_floor_cannot_cross_revisions(self):
        w = host()
        base = candidate(w)
        floor = send(w, "class_lower", inputs=EQUAL)
        current = w.handle(message("inspect"))
        move = w.handle(submit(current, score(0)))
        self.assertEqual(move["status"], "ok")
        self.reject(w, "E_SCOPE", "concretize", parent=base["ref"], point=SUSPECT)
        self.reject(w, "E_SCOPE", "check_tightness", **pair(base, floor))
        self.reject(w, "E_SCOPE", "resume", ticket=base["ticket"])
        self.reject(w, "E_SCOPE", "analyze", certificate=base["certificate"])

    def test_lower_is_independent_of_the_training_trace(self):
        w = host()
        low = send(w, "class_lower", inputs=EQUAL, limits=dict(limit=7))
        self.assertEqual(low["pending"], ["enumerate_decisions"])
        self.assertNotIn("certificate", low["evidence"])
        full = send(w, "resume", ticket=low["ticket"])
        self.assertEqual(full["status"], "requires_kernel")
        self.assertEqual(full["evidence"]["comparison"]["checked"], 8)
        self.assertEqual(full["evidence"]["lower"], {"rat": [4, 3]})
        self.assertEqual(full["evidence"]["attainment"], "open")
        other = deepcopy(JOBS)
        other["contract"]["guarantees"] = [dict(kind="ratio", reference="optimum", amount={"rat": [4, 3]})]
        alternate = host(other)
        report = send(alternate, "class_lower", inputs=EQUAL)
        self.assertNotEqual(report["scope"]["reference"], full["scope"]["reference"])
        self.assertEqual(report["evidence"]["lower"], {"rat": [1, 1]})
        self.reject(alternate, "E_SCOPE", "research_report", ref=low["ref"])

    def test_wrong_metric_class_and_unverified_bounds(self):
        w = host()
        base = candidate(w)
        floor = send(w, "class_lower", inputs=EQUAL)
        args = pair(base, floor)
        with patch("library.performance.verify", side_effect=AssertionError):
            for key in ("reference", "algorithm_class"):
                self.reject(w, "E_SCOPE", "check_tightness", **dict(args, **{key: "different"}))
            self.reject(w, "E_SCOPE", "check_tightness", **dict(args, lower=base["ref"]))
            self.reject(w, "E_SCOPE", "check_tightness", **dict(args, upper=dict(base["ref"], id="fake")))
            pending = send(w, "check_tightness", **args)
            self.assertEqual(pending["pending"], ["upper"])
            self.assertEqual(pending["tightness"], "open")

    def test_restart_recomputes_pending_and_rejects_ticket_changes(self):
        with TemporaryDirectory() as tmp:
            state = Path(tmp)/"agent.sqlite"
            w = host(state=state, checks=3)
            send(w, "apply", patch=SCAN)
            base = send(w, "analyze")
            row = send(w, "concretize", parent=base["ref"], point=SUSPECT, limits=dict(paths=0))
            with closing(sqlite3.connect(state)) as db, db:
                db.execute("UPDATE events SET result='{}'")
            restored = host(state=state, checks=3)
            history = send(restored, "history")
            self.assertEqual(history["research"][-1]["pending"], ["concrete_replay"])
            self.reject(restored, "E_EVIDENCE", "resume", ticket=dict(row["ticket"], operation="class_lower"))
            got = send(restored, "resume", ticket=row["ticket"])
            self.assertEqual(got["status"], "counterexample")
            self.assertEqual(got["resumed_from"], row["ref"])
            again = host(state=state, checks=3)
            self.reject(again, "E_BUDGET", "check")
            self.assertEqual(send(again, "research_report", ref=got["ref"])["status"], "counterexample")
            changed = deepcopy(JOBS)
            changed["analysis"]["algorithm_class"]["revision"] = "2"
            with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                host(changed, state=state, checks=3)

    def test_strictly_weaker_class_lower_leaves_a_gap(self):
        w = host()
        base = candidate(w)
        upper = send(w, "resume", ticket=base["ticket"])
        floor = send(w, "class_lower", inputs=BAD)
        with patch("library.performance.verify", side_effect=AssertionError):
            row = send(w, "check_tightness", **pair(upper, floor), limits=dict(modules=2))
            self.assertIn("composition", row["pending"])
            self.assertEqual(row["tightness"], "open")
            low = send(w, "resume", ticket=row["ticket"], limits=dict(limit=7))
            self.assertIn("kernel_lower", low["pending"])
        report = send(w, "resume", ticket=low["ticket"])
        self.assertEqual(report["status"], "kernel_bounds_checked")
        self.assertEqual(report["class_lower"], {"rat": [1, 1]})
        self.assertEqual(report["attainment"]["status"], "open")
        self.assertEqual(report["tightness"], "open")
        self.assertEqual(report["gap"], {"rat": [1, 3]})
        self.assertIn("close_gap", report["pending"])
        self.assertIn("attainment", report["pending"])

    def test_json_only_analysis_and_tightness_after_restart(self):
        proc = subprocess.run([sys.executable, "-B", "examples/agent/research.py"],
                              cwd=ROOT, capture_output=True, timeout=240)
        self.assertEqual(proc.returncode, 0, proc.stderr[-800:]+proc.stdout[-200:])
        report = json.loads(proc.stdout)
        self.assertEqual(report["status"], "kernel_tight_checked")
        self.assertEqual(report["failure"]["replay"]["certificate"]["inputs"], BAD)
        self.assertEqual(report["proposal"]["parameter"], {"rat": [2, 3]})
        self.assertEqual(report["upper"]["resumed_from"], report["paused"]["ref"])
        self.assertEqual(report["upper"]["proof"]["branches"]["small"]["weights"][-1], 3)
        self.assertEqual(report["upper"]["program_upper"], {"rat": [4, 3]})
        self.assertEqual(report["result"]["class_lower"], report["upper"]["program_upper"])
        self.assertEqual(report["result"]["attainment"]["status"], "attained")
        self.assertEqual(report["result"]["gap"], {"rat": [0, 1]})
        self.assertIn("tightRatio", report["result"]["proof"]["combination"]["axioms"])
        self.assertEqual(report["result"]["pending"], [])
        self.assertEqual(report["result"]["implementation_refinement"], "open")
