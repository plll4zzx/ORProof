"""Review independent command and assignment observations, including misleading equal pairs."""
from contextlib import contextmanager
from copy import deepcopy
from itertools import product
import sys
from unittest import TestCase
from unittest.mock import patch

from checks import cost_review as review, task_cost
from core.math import identity
from tests.test_revision import ROOT, example


class CostReview(TestCase):
    def test_duplicate_or_omitted_assignment_and_unexpected_route(self):
        names = ("core.contracts.check.check_exit", "core.analysis.evidence.compare", "formal.revision.render")
        for n in range(5):
            points = [dict(x=bits) for bits in product((0, 1), repeat=n)]
            visits = {k: points[:] for k in names}
            self.assertEqual(review.coverage(visits, "x", n), dict.fromkeys(names, 1))
            for bad in (dict(visits, other=points), {k: points for k in names[1:]},
                        dict(visits, **{names[0]: points[1:]}),
                        dict(visits, **{names[-1]: points+[points[0]]})):
                with self.assertRaises(ValueError):
                    review.coverage(bad, "x", n)
            if n:
                visits[names[1]][-1] = points[0]
                with self.assertRaises(ValueError):
                    review.coverage(visits, "x", n)

    def test_impossible_rss_and_duration_accounting(self):
        memory = dict(samples=4, missed=1, lean_samples=2, sampled_rss_bytes=100, host_rss_bytes=40,
                      descendants_rss_bytes=80, lean_rss_bytes=70)
        row = dict(compile_ns=1, execute_ns=2, verify_ns=4, wall_ns=7, memory=memory, counts=dict(lake_commands=2))
        review.measurements(row)
        for changes in (dict(samples=True), dict(missed=-1), dict(lean_samples=0), dict(lean_samples=5),
                        dict(lean_rss_bytes=90), dict(sampled_rss_bytes=79), dict(sampled_rss_bytes=121)):
            with self.assertRaises(ValueError):
                review.measurements(dict(row, memory=dict(memory, **changes)))
        for changes in (dict(wall_ns=6), dict(compile_ns=True), dict(verify_ns=-1, wall_ns=2)):
            with self.assertRaises(ValueError):
                review.measurements(dict(row, **changes))

    def test_subprocess_inventory_and_cleanup(self):
        commands = [("lake", "env", "lean", "--version"), ("lake", "build", "ORProof"),
                    ("lake", "env", "lean", "Replay.lean")]
        self.assertEqual(review.command_counts(commands), (3, 1))
        for bad in (("solver", "run"), ("lake", "build", "other"), ("lake", "env", "lean", "unknown.lean")):
            with self.assertRaises(ValueError):
                review.command_counts(commands+[bad])
        before = sys.getprofile()
        with self.assertRaises(KeyboardInterrupt):
            with review.launches():
                raise KeyboardInterrupt()
        self.assertIs(sys.getprofile(), before)

    def test_equal_but_forged_proofs_counts_and_missing_revisions(self):
        rows = [dict(index=i, status="observed", proof="real", counts=dict(reused=0)) for i in range(2)]
        data = {mode: deepcopy(rows) for mode in review.MODES}
        def cold(current, prove, work, mode, index):
            return rows[index]
        with patch.object(review, "verify", return_value=dict(status="unchanged", current="source")), \
                patch.object(review, "validate", return_value=data), patch.object(review, "regenerate", cold):
            def run():
                return review.review(ROOT, example("schedule"), example("schedule-changes"), {}, "pin", "baseline")
            self.assertEqual(run()["status"], "rechecked")
            for bad in (dict(proof="other"), dict(counts=dict(reused=1)), dict(index=0)):
                for mode in review.MODES:
                    data[mode][1] = dict(rows[1], **bad)
                with self.assertRaisesRegex(ValueError, "different execution"):
                    run()

    def test_input_scope_and_denominator_before_proving(self):
        manifest, changes = example("pack"), example("pack-changes")
        attempts = {mode: [dict(index=i, status="observed") for i in range(2)] for mode in review.MODES}
        report = dict(schema=review.SOURCE, status="observed", comparisons=["equal"]*2, stable=True,
                      request=identity("cost-input", [manifest, changes]), baseline="base", sources="src",
                      python=sys.version, platform=sys.platform, psutil="fixture", period_ms=10,
                      profiler=review.kernel.digest((ROOT/"checks/task_cost.py").read_text(encoding="utf8")),
                      memory="sampled_sum_rss_bytes", cache="in_process_proof_only", scope="local_integer_vector",
                      acceptance="open", attempts=attempts)
        def verify(obj, expect=None):
            pin = identity(review.SOURCE, obj)
            return review.validate(dict(obj, id=pin), expect or pin, "base", "src", manifest, changes)
        with patch.object(review, "version", return_value="fixture"), patch.object(review, "measurements"):
            self.assertEqual(verify(report), attempts)
            with self.assertRaises(ValueError):
                verify(report, "wrong")
            for wrong in (dict(sources="other"), dict(request="other"), dict(stable=1),
                          dict(comparisons=["equal"]), dict(acceptance="passed"),
                          dict(attempts=dict(attempts, cold=attempts["cold"][:1])),
                          dict(attempts=dict(attempts, cold=list(reversed(attempts["cold"]))))):
                with self.assertRaises(ValueError):
                    verify(dict(report, **wrong))

    def test_real_cold_commands_and_proof_match_measurement(self):
        @contextmanager
        def sample(period):
            stats = task_cost.Peak()
            stats.observe(10, 12, 11)
            yield stats
        manifest, changes = example("schedule"), example("schedule-changes")
        with patch.object(task_cost, "sample", sample):
            rows = task_cost.observe(ROOT, manifest, changes, "cold", 10)
        work = []
        prove = review.revision.verifier(cold=True, work=work)
        current = review.compile_task(ROOT, manifest)
        for i in range(2):
            if i:
                current = current.revise(changes[0])
            checked = review.regenerate(current, prove, work, "cold", i)
            self.assertEqual(checked, {k: rows[i][k] for k in checked})
