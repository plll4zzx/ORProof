"""A local observation cannot substitute for independent acceptance."""
from copy import deepcopy
from unittest import TestCase

from core.math import identity
from tests.p7 import m4_review as review


class Review(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = review.prepare()

    def setUp(self):
        self.run_record = dict(schema=review.m1.RUN, suite="portable", version=self.plan["version"],
                               tests=dict.fromkeys(self.plan["tests"], "passed"), acceptance="open",
                               incidents=[], ran=len(self.plan["tests"]), status="observed",
                               runtime=dict(system="fixture", machine="fixture", python="fixture"))
        plan = self.plan["experiments"]["scale"]
        cells = [dict(input=task["input"], n=task["n"], seed=task["seed"], arm=arm, status="timeout")
                 for task, arm in review.bench.grid(plan)]
        self.scale = dict(plan=identity(review.bench.SCHEMA, plan), cells=cells,
                          summary=review.bench.summarize(plan, cells))

    def test_roster_and_pending(self):
        p = self.plan
        self.assertEqual([len(p[key]) for key in ("cases", "families", "layers", "stages", "requirements",
                                                 "safety", "packages")], [5, 7, 9, 10, 52, 35, 4])
        self.assertEqual(sum(r["due"] for r in p["safety"].values()), 29)
        self.assertEqual(p["safety"]["S17"]["review"], "paused")
        self.assertTrue(p["safety"]["S32"]["due"])
        result = review.summarize(p, self.run_record, self.scale)
        self.assertEqual(result["acceptance"], "open")
        self.assertTrue(all(r["score"] is None for r in result["layers"].values()))
        self.assertTrue({"P7-04_original_contract", "full_regression", "scale_failures",
                         "independent_replay", "independent_selection_S32"} <= set(result["blockers"]))

    def test_stale_missing_or_relabelled(self):
        for change in (dict(version={}), dict(tests={}), dict(ran=0)):
            with self.assertRaises(ValueError):
                review.summarize(self.plan, dict(self.run_record, **change), self.scale)
        for change in (dict(plan="old"), dict(cells=self.scale["cells"][1:]), dict(summary=[])):
            with self.assertRaises(ValueError):
                review.summarize(self.plan, self.run_record, dict(self.scale, **change))

    def test_failure_visible(self):
        run = deepcopy(self.run_record)
        name = self.plan["layers"]["L1"]["tests"][0]
        run["tests"][name] = "error"
        run["status"] = "failed"
        result = review.summarize(self.plan, run, self.scale)
        self.assertIn("scenario_failures", result["blockers"])
        self.assertEqual(result["layers"]["L1"]["outcomes"][name], "error")
