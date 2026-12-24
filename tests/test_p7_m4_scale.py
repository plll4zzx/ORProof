"""Calibration and rejection controls for the paired scale experiment."""
from copy import deepcopy
from unittest import TestCase
from unittest.mock import patch

from core import semantics
from formal import kernel
from tests.p7 import m4_benchmark as bench
from tests.p7 import m4_scale as scale


class Scale(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        kernel.lake(kernel.ROOT, "build", "ORProof.Gap", "ORProof.SymbolicMap").check_returncode()

    def test_exhaustive_calibration(self):
        for seed in bench.SEEDS:
            for m in scale.draw(6, seed, width=3):
                optimum = min(cost for x in semantics.points(m)
                              for failures, cost in [semantics.source_value(m, x)] if not failures)
                for arm in scale.ARMS:
                    point, cost = scale.solve(m, arm, dict(block_bytes=0))
                    self.assertEqual(cost, optimum)
                    self.assertEqual(semantics.source_value(m, point), ([], optimum))

    def test_structure(self):
        m = scale.draw(64, 501)[0]
        fixed, groups = scale.parts(m, "cooperative")
        self.assertEqual(fixed, {0:0})
        self.assertEqual(len(groups), 21)
        self.assertEqual(len(scale.parts(m, "no_reformulation")[1]), 1)
        self.assertEqual(sorted(i for axes, _ in groups for i in axes), list(range(1, 64)))

    def test_toggles_and_kernel(self):
        models = scale.draw(9, 77)
        for arm, methods in [("cooperative", ["combine_rows@1", "reuseLower"]),
                             ("no_lookup", ["lp_dual", "reuseLower"]),
                             ("no_reuse", ["combine_rows@1", "combine_rows@1"])]:
            events = []
            scale.research(models, arm, scale.CLOCK(), events.append)
            state = events[-1]
            self.assertEqual(state["status"], "accepted", state["log"][:800])
            self.assertEqual([s["method"] for s in state["metrics"]], methods)
            if arm == "cooperative":
                original = deepcopy(state["results"])
        for bad in ("prices", "revision"):
            altered = deepcopy(models)
            results = deepcopy(original)
            if bad == "prices":
                results[0]["prices"] = (1, [0]*len(results[0]["prices"][1]))
            else:
                altered[1]["objective"][1] += 1
            status, axioms, _ = kernel.audited_module(kernel.ROOT, *scale.render(altered, results))
            self.assertNotEqual(status, "accepted")
            self.assertIn("sorryAx", axioms["lower0" if bad == "prices" else "lower1"])

    def test_full_denominator(self):
        plan = bench.manifest()
        cells = [dict(input=t["input"], n=t["n"], seed=t["seed"], arm=a, status="timeout")
                 for t, a in bench.grid(plan)]
        self.assertEqual(len(cells), 54)
        rows = bench.summarize(plan, cells)
        self.assertEqual(sum(len(r["failures"]) for r in rows), len(cells))
        self.assertTrue(all(not r["paired_delta_ns"] and r["elapsed_ns"] is None for r in rows))
        for malformed in (cells[:-1], cells[::-1], cells+[cells[0]]):
            with self.assertRaises(ValueError):
                bench.summarize(plan, malformed)

    def test_plan_drift_precedes_execution(self):
        plan = bench.manifest()
        with patch.object(bench, "load", return_value=plan), patch.object(bench, "supervise") as run:
            with self.assertRaisesRegex(ValueError, "changed plan"):
                bench.run(bench.ROOT, "stale")
            run.assert_not_called()
