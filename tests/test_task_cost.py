"""Q04 measurements must not mask a different mathematical result or a missing check."""
from collections import Counter
from contextlib import contextmanager
import sys
from unittest import TestCase
from unittest.mock import patch

from checks import task_cost as cost
from tests.test_revision import ROOT, example


class TaskCost(TestCase):
    def test_simultaneous_rss_and_missing_samples(self):
        stats = cost.Peak()
        self.assertIsNone(stats.report()["sampled_rss_bytes"])
        self.assertFalse(stats.covered(0))
        stats.observe(90, 0, 0)
        self.assertFalse(stats.covered(1))
        stats.observe(30, 80, 70)
        stats.observe(45, 50, 40)
        stats.missed += 1
        self.assertTrue(stats.covered(1))
        self.assertEqual(stats.report(), dict(samples=3, missed=1, lean_samples=2,
                         sampled_rss_bytes=110, host_rss_bytes=90, descendants_rss_bytes=80, lean_rss_bytes=70))
        with self.assertRaises(ValueError):
            stats.observe(30, 5, 6)

    def test_same_verdict_still_requires_the_same_proof_and_execution(self):
        row = dict(index=0, status="observed", revision="R", task="T", program="P", execution="E",
                   proof="A", toolchain="V", verdict="proved", wall_ns=10)
        attempts = dict(incremental=[row], cold=[dict(row, wall_ns=1)])
        self.assertEqual(cost.pair(attempts, 2), ["equal", "incomplete"])
        for key in ("revision", "task", "program", "execution", "proof", "toolchain", "verdict"):
            attempts["cold"] = [dict(row, **{key: "other"})]
            self.assertEqual(cost.pair(attempts, 1), ["mismatch"])
        attempts["cold"] = [dict(index=0, status="failed")]
        self.assertEqual(cost.pair(attempts, 1), ["incomplete"])

    def test_missing_calls_and_reused_cold_goal_rejected(self):
        execution = dict(counts=dict(solver_calls=0), cost=dict(phases={"query": dict(solver_calls=0)}),
                         exit=dict(checked_points=2))
        proof = dict(revision="r", local=dict(goals=[dict(site="a")], pending=0), axioms={}, checked_points=2)
        work = dict(revision="r", reused=["a"], rechecked=[], cold=False)
        counts = Counter({"box:"+k: 1 for k in ("core.contracts.check.check_exit", "core.analysis.evidence.compare",
                                                "formal.revision.render")})
        self.assertEqual(cost.accounting(execution, proof, work, counts)["finite_optimization_calls"], 2)
        for wrong in (dict(work, cold=True), dict(work, rechecked=["a"]), dict(work, reused=[])):
            with self.assertRaisesRegex(ValueError, "goals"):
                cost.accounting(execution, proof, wrong, counts)
        with self.assertRaisesRegex(ValueError, "enumeration"):
            cost.accounting(execution, proof, work, Counter())
        execution["counts"]["solver_calls"] = 1
        with self.assertRaisesRegex(ValueError, "charges"):
            cost.accounting(execution, proof, work, counts)

    def test_real_revision_without_memory_cannot_complete_measurement(self):
        @contextmanager
        def missing(period):
            yield cost.Peak()
        original = sys.getprofile()
        with patch.object(cost, "sample", missing):
            rows = cost.observe(ROOT, example("schedule"), example("schedule-changes"), "incremental", 10)
        self.assertIs(sys.getprofile(), original)
        self.assertEqual([r["status"] for r in rows], ["partial", "partial"])
        counts = rows[1]["counts"]
        self.assertEqual((counts["local_goals"], counts["reused"], counts["rechecked"]), (15, 14, 1))
        self.assertEqual((counts["solver_calls"], counts["finite_optimization_calls"]), (0, 2))
        self.assertEqual(counts["lean_modules"], 2)
        self.assertEqual(counts["points_per_pass"], 8)

    def test_interruption_retained_and_profiler_restored(self):
        @contextmanager
        def observed(period):
            stats = cost.Peak()
            stats.observe(30, 0, 0)
            yield stats
        prior = sys.getprofile()
        with patch.object(cost, "sample", observed), patch.object(cost, "run", side_effect=RuntimeError):
            rows = cost.observe(ROOT, example("pack"), example("pack-changes"), "cold", 10)
        self.assertEqual(len(rows), 1)
        self.assertEqual((rows[0]["status"], rows[0]["stage"]), ("failed", "execute"))
        self.assertEqual(rows[0]["memory"]["samples"], 1)
        self.assertIs(prior, sys.getprofile())
