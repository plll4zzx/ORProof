"""Synthetic dispatch acceptance. No optimization certificate grants permission."""
from contextlib import closing
from copy import deepcopy
from dataclasses import replace
from pathlib import Path
import sqlite3
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.decision import Replay
from core.math import Diagnostic, load
from formal import kernel
from formal.dispatch import _module
from frontends.dispatch import run
from library.allocation.data import snapshot
from library.allocation.dispatch import Dispatch, _solve, _tighter
from library.allocation.model import enumerate_allocations, original

EXAMPLES = Path(__file__).resolve().parents[1]/"examples/production"
TASK = load(EXAMPLES/"task.json")
STREAM = load(EXAMPLES/"events.json")
EVENTS = STREAM["events"]


def replay(events=EVENTS, task=TASK, **options):
    return Replay(Dispatch(task), events, **options).run()


def get(report, name):
    return next(r for r in report["results"] if r["id"] == name)


def outcome(report, name):
    return get(report, name)["outcome"]


class HostEvents(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.r = replay()

    def test_duplicate_confirmation_and_effective_order(self):
        r = self.r
        self.assertEqual(r["release"], "withheld")
        self.assertEqual(r["consumed"], 42)
        self.assertEqual([x["index"] for x in r["results"] if x["outcome"]["status"] == "duplicate"], [6, 11])
        self.assertEqual(r["state"]["completed"][0][0], 1)
        self.assertEqual(r["state"]["locked"][2][1], 1)
        self.assertEqual(r["results"][10]["state"], r["results"][11]["state"])
        self.assertEqual(r["results"][5]["state"]["completed"][0][0], 0)
        self.assertEqual(outcome(r, "earlier")["interval"], [1950, 2050])
        self.assertTrue(outcome(r, "earlier")["superseded"])
        corrected = outcome(r, "earlier")["corrections"]
        self.assertEqual([p["plan"] for p in corrected], ["inFlight"])
        self.assertEqual(corrected[0]["case"], "loss1")
        self.assertFalse(corrected[0]["audit"]["feasible"])
        self.assertEqual(outcome(r, "inFlight")["proof"]["score"], [6, 0])
        self.assertEqual([(p["start"], p["stop"]) for p in r["state"]["intervals"]],
                         [(1800, 1950), (1950, 2050), (2050, 2400)])
        self.assertEqual(get(r, "earlier")["state"]["view"], get(r, "breakdown")["state"]["view"])
        self.assertEqual(r["state"]["base"], "loss2")
        self.assertFalse(r["state"]["eligible"])
        self.assertEqual(sum(x["outcome"]["status"] == "simulated_adoption" for x in r["results"]), 3)

    def test_future_cases_hidden_and_prefix_independent(self):
        task = deepcopy(TASK)
        task["scenarios"]["repair2"]["price"][3] += 9
        events = deepcopy(EVENTS)
        events[17] = None
        self.assertEqual(Replay(Dispatch(task), events).run(17), replay(EVENTS[:17]))
        self.assertEqual(outcome(self.r, "early")["reasons"], ["not_visible"])
        later = deepcopy(EVENTS[:1])
        later[0]["data"]["effective"] += 1
        with self.assertRaisesRegex(Diagnostic, "E_EVENT"):
            replay(later)
        task["scenarios"]["base"]["as_of"] = "2026-12-20T06:31:00+08:00"
        with self.assertRaisesRegex(Diagnostic, "E_EVENT"):
            replay(EVENTS[:1], task)

    def test_repair_isolation_and_two_authorities(self):
        r = self.r
        self.assertEqual(outcome(r, "original")["status"], "infeasible")
        self.assertEqual(outcome(r, "secondOnly")["proof"]["shortage"], 1)
        repaired = outcome(r, "new")
        self.assertEqual(repaired["proof"]["score"], [14, 2])
        self.assertEqual(repaired["original"]["snapshot"], outcome(r, "original")["snapshot"])
        self.assertNotEqual(repaired["original"]["snapshot"], repaired["snapshot"])
        self.assertEqual(outcome(r, "weaker")["reasons"], ["objective_mismatch"])
        self.assertEqual(outcome(r, "noGrant")["reasons"], ["missing_dispatch"])
        self.assertEqual(outcome(r, "pending")["reasons"], ["missing_procurement"])
        self.assertEqual(outcome(r, "C")["approvals"], dict(dispatch="repairGrant", procurement="buy"))
        self.assertEqual(outcome(r, "manual")["reasons"], ["missing_procurement"])
        self.assertEqual(get(r, "retract")["state"]["eligible"], False)
        self.assertEqual(outcome(r, "original")["proof"]["status"], "infeasible")

    def test_deadline_expiry_and_safe_fallback(self):
        for key in ("keep", "keepRepair"):
            self.assertEqual(outcome(self.r, key)["status"], "continue_previous")
        self.assertEqual(outcome(self.r, "tooLate")["reasons"], ["timed_out"])
        self.assertIn("expired_snapshot", outcome(self.r, "expired")["reasons"])
        self.assertIn("stale_snapshot", outcome(self.r, "old")["reasons"])
        failed = outcome(self.r, "stop")
        self.assertEqual(failed["status"], "manual")
        self.assertIn("infeasible_now", failed["reasons"])
        self.assertIn("BR02", failed["audit"]["failed_rules"])
        events = deepcopy(EVENTS[:9])
        events[4]["data"]["until"] = 1831
        self.assertEqual(outcome(replay(events), "keep")["status"], "manual")
        events = deepcopy(EVENTS[:9])
        events[7]["data"]["budget"] = 5
        self.assertEqual(outcome(replay(events), "keep")["reasons"], ["not_timed_out"])

    def test_role_binding_retries_and_conflicting_id(self):
        events = deepcopy(EVENTS[:6])
        events[4]["data"]["digest"] = "a"*64
        invalid = replay(events)
        self.assertEqual(outcome(invalid, "baseGrant")["reasons"], ["unbound_grant"])
        self.assertEqual(outcome(invalid, "A")["status"], "withheld")
        events[4]["source"] = "planner"
        with self.assertRaisesRegex(Diagnostic, "E_AUTHORITY"):
            replay(events)
        retry = dict(EVENTS[4], at=1825)
        self.assertEqual(replay(EVENTS[:7]+[retry])["results"][-1]["outcome"]["status"], "duplicate")
        with self.assertRaisesRegex(Diagnostic, "E_DUPLICATE"):
            replay(EVENTS[:7]+[dict(retry, data={})])
        second = dict(EVENTS[5], at=1825, id="another")
        self.assertEqual(outcome(replay(EVENTS[:7]+[second]), "another")["reasons"], ["already_processed"])
        bad = deepcopy(EVENTS[:12])
        bad[-1]["at"] = 0
        with self.assertRaisesRegex(Diagnostic, "E_EVENT"):
            replay(bad)

    def test_timeout_must_not_continue_another_repair(self):
        events = deepcopy(EVENTS[:30])
        events += [dict(EVENTS[7], at=2125, id="other",
                        data=dict(case="late", objectives=["cost", "moved"], budget=0)),
                   dict(EVENTS[8], at=2126, id="different", data=dict(plan="other"))]
        failed = outcome(replay(events), "different")
        self.assertEqual(failed["status"], "manual")
        self.assertEqual(failed["reasons"], ["different_task"])
        self.assertNotEqual(failed["gate"]["planned"], failed["gate"]["requested"])

    def test_commitments_and_retained_bound(self):
        proof = outcome(self.r, "updated")["proof"]
        self.assertEqual(proof["method"], "retained_bound")
        self.assertEqual(proof["retained"], dict(plan="base", lower=[6, 0]))
        self.assertEqual(proof["score"], [6, 0])
        self.assertNotEqual(outcome(self.r, "updated")["view"], outcome(self.r, "base")["view"])
        with patch("library.allocation.model.solve", side_effect=AssertionError):
            s = snapshot(TASK, "base")
            s2 = replace(s, locked=((2, 0, 0, 0), *s.locked[1:]))
            prior = dict(status="optimal", id="base", snapshot=s, point=proof["point"], score=proof["score"])
            self.assertEqual(_solve(s2, prior)["method"], "retained_bound")
        self.assertFalse(_tighter(s, replace(s, price=(1, 2, 7, 3))))
        self.assertFalse(_tighter(s, replace(s, capacity=(4, 3, 0, 0))))
        bad = deepcopy(EVENTS[:11])
        bad[-1]["data"]["quantity"] = 3
        with self.assertRaisesRegex(Diagnostic, "E_EVENT"):
            replay(bad)
        late = dict(EVENTS[9], at=2400)
        with self.assertRaisesRegex(Diagnostic, "E_EVENT"):
            replay(EVENTS[:6]+[late])

    def test_late_execution_above_reference(self):
        s = snapshot(TASK, "base")
        # A late confirmation of B in N2 can exceed the current reference.
        s = replace(s, locked=(s.locked[0], (0, 2, 0, 0), s.locked[2]))
        result = _solve(s)
        direct = enumerate_allocations(original(s), 1000)
        self.assertEqual(result["score"], list(direct["score"]))
        self.assertEqual(result["score"], [6, 2])
        self.assertEqual(result["point"]["x"][5], 2)

    def test_restart_replays_only_the_trusted_prefix(self):
        with TemporaryDirectory() as tmp:
            db = Path(tmp)/"history.sqlite"
            first = replay(EVENTS[:17], state=db)
            restored = replay(state=db, expected=first["checkpoint"])
            self.assertEqual(self.r, restored)
            with self.assertRaisesRegex(Diagnostic, "E_STALE"):
                replay(state=db, expected=first["checkpoint"])
            modified = deepcopy(EVENTS)
            modified[4]["data"]["until"] -= 1
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                replay(modified, state=db)
            with closing(sqlite3.connect(db)) as conn, conn:
                conn.execute("UPDATE events SET result='{}' WHERE seq=5")
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                replay(state=db)

    def test_atomic_compare_and_commit(self):
        with TemporaryDirectory() as tmp:
            db = Path(tmp)/"history.sqlite"
            r = replay(EVENTS[:5], state=db)
            stale = Replay(Dispatch(TASK), EVENTS, state=db, expected=r["checkpoint"])
            other = EVENTS[:5]+[dict(EVENTS[17], at=1820,
                                    data=dict(EVENTS[17]["data"], effective=1820))]
            newer = replay(other, state=db, expected=r["checkpoint"])
            with self.assertRaisesRegex(Diagnostic, "E_STALE"):
                stale.run(6)
            self.assertEqual(len(stale.rows), 5)
            self.assertEqual(replay(other, state=db), newer)
            self.assertFalse(newer["state"]["eligible"])


class AdmissionProof(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = run(TASK, STREAM)

    def test_checked_trace(self):
        self.assertEqual(self.report["release"], "withheld")
        axioms = self.report["proof"]["axioms"]
        for name in ("ORProof.Dispatch.admitted", "ORProof.Dispatch.retain", "traceSafety"):
            self.assertIn(name, axioms)
            self.assertLessEqual(set(axioms[name]), {"propext", "Quot.sound", "Classical.choice"})

    def test_lean_rejects_false_adoption_and_continuation(self):
        for name, status in (("pending", "simulated_adoption"), ("manual", "continue_previous"),
                             ("old", "simulated_adoption"), ("tooLate", "simulated_adoption")):
            report = deepcopy(self.report)
            outcome(report, name)["status"] = status
            source, names = _module(report["results"])
            result, _, log = kernel.check_module(kernel.ROOT, source, names)
            self.assertNotEqual(result, "accepted", name)
            self.assertIn("decide", log)

    def test_reject_forged_receipt(self):
        fake = deepcopy(self.report)
        outcome(fake, "new")["proof"]["score"] = [14]
        with self.assertRaisesRegex(Diagnostic, "E_REPLAY"):
            run(TASK, STREAM, saved=fake)
