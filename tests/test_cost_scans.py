"""Independent reduction of timed Q04 samples. RSS is observed, never a proven peak."""
from copy import deepcopy
from unittest import TestCase
from unittest.mock import patch

from checks import cost_review, task_cost
from core.math import identity
from tests.test_revision import example


def step():
    # The maximum host and maximum descendants occurred in different scans.
    return dict(index=0, status="observed", compile_ns=15, execute_ns=5, verify_ns=40, wall_ns=60,
                counts=dict(lake_commands=2), memory=dict(
                    samples=3, missed=1, lean_samples=1, sampled_rss_bytes=110,
                    host_rss_bytes=90, descendants_rss_bytes=80, lean_rss_bytes=70,
                    truncated=False, window_ns=65,
                    scans=[[1,5,90,0,0],[9,10],[19,21,30,80,70],[40,50,45,50,0]]))


class CostScans(TestCase):
    def test_coincident_peak_and_gap(self):
        row = step()
        self.assertEqual(cost_review.reduce_scans(row),
                         dict(peak_scan=2,peak_bytes=110,verification_lean_scans=1,samples=3,missed=1))
        # A plausible number within the old marginal bounds can still be false.
        row["memory"]["sampled_rss_bytes"] = 170
        with self.assertRaisesRegex(ValueError, "scan peaks"):
            cost_review.reduce_scans(row)
        row = step()
        row["memory"]["scans"][2][:2] = [12,19]
        with self.assertRaisesRegex(ValueError, "coverage"):
            cost_review.reduce_scans(row)

    def test_scan_gaps_damaged_intervals_and_lean_subtotals(self):
        for edit in (lambda m:m.update(truncated=True), lambda m:m.update(window_ns=59),
                     lambda m:m["scans"].pop(1), lambda m:m["scans"].reverse(),
                     lambda m:m["scans"][0].__setitem__(2,False),
                     lambda m:m["scans"][1].append(0), lambda m:m["scans"][2].__setitem__(4,81),
                     lambda m:m["scans"][3].__setitem__(1,70), lambda m:m.update(missed=2),
                     lambda m:m.update(lean_samples=2)):
            row = step()
            edit(row["memory"])
            with self.assertRaises(ValueError):
                cost_review.reduce_scans(row)

    def test_exhausted_recorder_cannot_issue_an_observed_row(self):
        with task_cost.sample(10, start=task_cost.monotonic_ns(), capacity=0) as stats:
            pass
        self.assertTrue(stats.report()["truncated"])
        self.assertFalse(stats.covered(0))
        self.assertEqual(stats.rows, [])

    def test_reidentified_summary_rejected_before_any_new_execution(self):
        manifest, edits = example("pack"), example("pack-changes")
        report = dict(schema=task_cost.SCHEMA, status="observed", comparisons=["equal"]*2, stable=True,
                      request=identity("cost-input", [manifest, edits]), baseline="b", sources="s",
                      python=task_cost.sys.version, platform=task_cost.sys.platform, psutil="fixture", period_ms=10,
                      profiler=task_cost.kernel.digest(task_cost.Path(task_cost.__file__).read_text(encoding="utf8")),
                      memory="timed_sum_rss_bytes", cache="in_process_proof_only", scope="local_integer_vector",
                      acceptance="open", attempts={mode:[step(), dict(step(),index=1)] for mode in task_cost.MODES})
        def validate(row):
            pin = identity(task_cost.SCHEMA,row)
            return cost_review.validate(dict(row,id=pin),pin,"b","s",manifest,edits)
        with patch.object(cost_review, "version", return_value="fixture"):
            self.assertEqual(validate(report),report["attempts"])
            damaged = deepcopy(report)
            damaged["attempts"]["incremental"][1]["memory"]["scans"][2][2] += 1
            with self.assertRaisesRegex(ValueError, "scan peaks"):
                validate(damaged)
