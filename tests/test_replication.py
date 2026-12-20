"""Checks for repeated scale trials, pairing, time accounting, and archive replay."""
from collections import Counter
from copy import deepcopy
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic, identity, load
from library.allocation import replication as study
from library.allocation import study as single
from library.allocation import portfolio, trial
from library.allocation.portfolio import MODES

PLAN = load(single.PLAN.parent/"repeated.json")
RESULTS = single.PLAN.parent/"repeated-results.json"


class ScheduledStudy(TestCase):
    def test_same_tasks_distinct_scheduled_runs(self):
        manifest, specs = study.prepare(PLAN)
        self.assertEqual(manifest["id"], study.prepare(deepcopy(PLAN))[0]["id"])
        self.assertEqual(len(specs), 9)
        self.assertEqual(len(manifest["schedule"]), 162)
        for c in manifest["cases"]:
            slots = [s for s in manifest["schedule"] if s["input"] == c["input"]]
            self.assertEqual(Counter((s["repeat"], s["mode"]) for s in slots),
                             Counter((rep, mode) for rep in range(3) for mode in MODES))
            self.assertEqual(len({s["seed"] for s in slots}), 1)
            self.assertEqual(len({s["mode"] for s in slots[::len(MODES)]}), 3)
            data = specs[c["input"]]
            self.assertEqual(sum(data["deadlines"]), PLAN["tiers"][c["tier"]]["eligible"])
        for k in ("seeds", "tiers", "modes", "quality", "budget", "repeats"):
            with self.subTest(key=k):
                plan = deepcopy(PLAN)
                for name in ("seeds", "tiers", "modes"):
                    if name == k:
                        plan[k].pop()
                if k == "quality":
                    plan[k]["tolerance"] = 0
                if k == "budget":
                    plan[k]["wall_ms"] += 1
                if k == "repeats":
                    plan[k] += 1
                with patch.object(single, "run", side_effect=AssertionError), self.assertRaises(Diagnostic):
                    study.repeated(plan, expected=manifest["id"])

    def test_invalid_plan_rejected_before_first_worker(self):
        for bad in (dict(seeds=[506, 506]), dict(seeds=[506, True]), dict(repeats=1),
                    dict(modes=list(reversed(PLAN["modes"]))), dict(order="adaptive"),
                    dict(tiers=list(reversed(PLAN["tiers"]))), dict(enumeration_cap=80)):
            with patch.object(single, "run", side_effect=AssertionError), self.assertRaises(Diagnostic):
                study.repeated(dict(PLAN, **bad))

    def test_zero_budget_retains_empty_denominators(self):
        plan = dict(PLAN, seeds=[1, 2], repeats=2, budget=dict(PLAN["budget"], wall_ms=0, reserve_ms=0))
        saved = study.repeated(plan)
        self.assertEqual(len(saved["runs"]), 72)
        self.assertFalse(saved["summary"]["calibrated"])
        self.assertEqual(saved["summary"]["admitted"], 0)
        for tier in saved["summary"]["tiers"]:
            for arm in tier["arms"].values():
                self.assertEqual(arm["outcomes"], dict(timeout=4))
                self.assertEqual(arm["measurements"]["first_feasible_ns"]["n"], 0)
                self.assertEqual(arm["between"]["elapsed_ns"]["n"], 2)
            for c in tier["contrasts"].values():
                self.assertEqual(c["neither"], 4)
                self.assertIsNone(c["deltas"])
        with patch.object(single, "run", side_effect=AssertionError):
            self.assertEqual(study.repeated(plan, saved), saved)

    def test_lexicographic_regression_and_lost_success(self):
        a = dict(seed=1, repeat=0, input="a", score=[5, 3], admitted=True, elapsed_ns=100,
                 first_feasible_ns=10)
        b = dict(a, score=[6, 0], first_feasible_ns=9)
        miss = dict(a, admitted=False)
        r = study.compare({1: a, 2: b, 3: a, 4: miss, 5: a}, {1: b, 2: a, 3: miss, 4: a, 5: dict(a, score=[5, 4])})
        self.assertEqual((r["common"], r["gained"], r["lost"]), (3, 1, 1))
        self.assertEqual((r["better"], r["worse"]), (1, 2))
        self.assertEqual(r["deltas"][0]["moved_delta"], -3)
        with self.assertRaises(Diagnostic):
            study.compare({1: a}, {1: dict(a, input="other")})
        with self.assertRaises(Diagnostic):
            study.compare({1: a}, {})

    def test_missing_measurements_are_not_zero(self):
        self.assertEqual(study.distribution([100, 1, None, 10, 20]),
                         dict(n=4, minimum=1, median_low=10, maximum=100))
        self.assertIsNone(study.distribution([None])["median_low"])

    def test_rechecking_does_not_build_a_second_network(self):
        manifest, specs = study.prepare(PLAN)
        data = specs[manifest["cases"][0]["input"]]
        for mode in ("cooperative", "no_catalog", "no_reuse"):
            req = study._request(PLAN, data, mode, "a"*64)
            req["quality"] = dict(reference="absolute", tolerance=0)
            seen = []
            with patch.object(portfolio, "flow_model", wraps=portfolio.flow_model) as build, patch.object(
                    portfolio, "replay", wraps=portfolio.replay) as check, patch.object(
                    portfolio, "lookup", wraps=portfolio.lookup) as lookup:
                trial.execute(req, iter(range(10000)).__next__, lambda s: seen.append(deepcopy(s)))
            self.assertEqual(build.call_count, 1, mode)
            self.assertEqual(check.call_count, 2 if mode == "no_reuse" else 0)
            self.assertEqual(lookup.call_count, 0 if mode == "no_catalog" else 1)
            self.assertEqual(seen[-1]["report"]["ledger"]["stop"], "optimal")


class ArchivedStudy(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.saved = load(RESULTS)

    def test_recheck_every_registered_slot_without_search(self):
        with patch.object(single, "run", side_effect=AssertionError):
            checked = study.repeated(PLAN, self.saved)
        self.assertEqual(checked["digest"], self.saved["digest"])
        self.assertEqual(len({r["task"] for r in checked["runs"]}), 162)
        summary = checked["summary"]
        self.assertEqual(len(summary["calibration"]), 9)
        self.assertTrue(summary["calibrated"])
        for tier in summary["tiers"]:
            self.assertEqual(tier["distinct_instances"], 3)
            for arm in tier["arms"].values():
                self.assertEqual(sum(arm["outcomes"].values()), 9)
                self.assertEqual([r["n"] for r in arm["within"]], [3, 3, 3])
                self.assertEqual(arm["between"]["elapsed_ns"]["n"], 3)
            for c in tier["contrasts"].values():
                self.assertEqual(c["lost"]+c["gained"]+c["neither"]+c["common"], 9)
                self.assertEqual(c["better"]+c["worse"]+c["tie"], c["common"])
        self.assertTrue(any(r["outcome"] == "timeout" and r["score"] and not r["admitted"]
                            for r in checked["rows"]))

    def test_repeat_substitution_and_missing_trials(self):
        rows = self.saved["rows"]
        repeat = next(i for i, r in enumerate(rows) if r["input"] == rows[0]["input"] and
                      r["mode"] == rows[0]["mode"] and r["repeat"] == 1)
        for how in ("delete", "replace", "reorder", "null"):
            altered = deepcopy(self.saved)
            runs = altered["runs"]
            if how == "delete":
                runs.pop()
            elif how == "replace":
                runs[0] = runs[repeat]
            elif how == "null":
                runs[0] = None
            else:
                runs[0], runs[1] = runs[1], runs[0]
            with patch.object(single, "run", side_effect=AssertionError), self.assertRaises(Diagnostic):
                study.repeated(PLAN, altered)

    def test_overrun_and_invalid_phase_charges(self):
        row = deepcopy(self.saved["runs"][0])
        _, specs = study.prepare(PLAN)
        slot = self.saved["rows"][0]
        req = study._request(PLAN, specs[slot["input"]], slot["mode"], slot["tag"])
        self.assertTrue(study._measure(req, row)["admitted"])
        row["worker"]["elapsed_ns"] = PLAN["budget"]["wall_ms"]*10**6+1
        self.assertFalse(study._measure(req, row)["admitted"])
        row["worker"]["state"]["timing"]["attempts"][0]["build_ns"] = row["worker"]["elapsed_ns"]
        with self.assertRaises(Diagnostic):
            study._measure(req, row)

    def test_falsified_rechecks_and_observations(self):
        for key, wrong in (("replayed_events", 5), ("network_built", True), ("recovery_and_verify_ns", 0)):
            saved = deepcopy(self.saved)
            run = saved["runs"][0]
            run["worker"]["state"]["timing"]["attempts"][0][key] = wrong
            run["digest"] = identity("trial.v1", [run["task"], run["worker"]])
            with patch.object(single, "run", side_effect=AssertionError), self.assertRaisesRegex(Diagnostic, "E_STUDY"):
                study.repeated(PLAN, saved)

    def test_switches_distinguish_bypassed_calls(self):
        rows = self.saved["rows"]
        self.assertTrue(any(r["replayed_events"] > 0 for r in rows if r["mode"] == "no_reuse"))
        self.assertTrue(any(r["network_built"] for r in rows if r["mode"] == "no_catalog"))
        for row in rows:
            if row["mode"] == "no_rewrite":
                self.assertFalse(row["network_built"])
            if row["mode"] == "no_catalog":
                self.assertFalse(row["catalog_matched"])
            if row["mode"] != "no_reuse":
                self.assertEqual(row["replayed_events"], 0)
            self.assertEqual(row["elapsed_ns"], row["unassigned_ns"]+
                             sum(row[k] or 0 for k in study.MEASUREMENTS[3:]))
