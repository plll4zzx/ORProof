"""P5-06. Stopping, budget failures and evidence replay across allocation backends."""
from copy import deepcopy
from itertools import product
from unittest import TestCase
from unittest.mock import patch

from core.backends.portfolio import Budget, Checked, Portfolio, quality, replay
from core.math import Diagnostic, identity, load
from library.allocation.data import snapshot
from library.allocation.model import enumerate_allocations, original
from library.allocation.portfolio import encode, price_bound, price_witness
from library.allocation.study import MODES, PLAN, TEMPLATE, generate, study, trial

DATA = load(TEMPLATE)
PLAN_SPEC = load(PLAN)
POLICY = PLAN_SPEC["quality"]


def request(mode="cooperative", case="repair1", **budget):
    return dict(data=DATA, case=case, mode=mode, quality=POLICY, enumeration_cap=100000,
                budget=dict(dict(PLAN_SPEC["budget"], wall_ms=15000), **budget))


def ledger(reference="optimum", budget=Budget(100, 20, 100000000)):
    def feasible(payload):
        if payload != {"x": 1}:
            raise Diagnostic("E_FEASIBLE", "/x", 1, payload)
        return Checked(upper=1080, point=payload)
    def bound(payload):
        if payload != {"row": 0}:
            raise Diagnostic("E_PROOF", "/row", 0, payload)
        return Checked(lower=1030)
    return Portfolio("instance", dict(POLICY, reference=reference), budget,
                     dict(heuristic=feasible, relaxation=bound))


class Exchange(TestCase):
    def test_reference_changes_stop_and_replay(self):
        for reference, stop, right in (("incumbent", "quality", 50760), ("optimum", None, 48410)):
            run = ledger(reference)
            run.receive("heuristic", run.scope, dict(x=1), 2, lambda: 3)
            run.receive("relaxation", run.scope, dict(row=0), 4, lambda: 5)
            self.assertEqual(run.stop, stop)
            self.assertEqual((run.quality["left"], run.quality["right"]), (50000, right))
            self.assertEqual(replay(ledger(reference), run.report()), run.report())
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            replay(ledger("incumbent"), run.report())

    def test_exact_boundaries_and_nonpositive_denominators(self):
        self.assertTrue(quality(POLICY, 1000, 1047)["reached"])
        self.assertFalse(quality(POLICY, 1000000, 1047001)["reached"])
        self.assertTrue(quality(POLICY, 0, 0)["reached"])
        self.assertFalse(quality(POLICY, 0, 1)["reached"])
        self.assertFalse(quality(POLICY, -2, -1)["reached"])
        self.assertTrue(quality(dict(reference="absolute", tolerance=1), -2, -1)["reached"])
        with self.assertRaisesRegex(Diagnostic, "E_CONFLICT"):
            quality(POLICY, 2, 1)
        with self.assertRaisesRegex(Diagnostic, "E_QUALITY"):
            quality(dict(POLICY, tolerance=-1), 2, 3)

    def test_cancelled_foreign_and_rejected_messages(self):
        run = ledger()
        run.receive("heuristic", "another snapshot", dict(x=1), 1, lambda: 2)
        run.receive("heuristic", run.scope, dict(x=2), 3, lambda: 4)
        run.receive("heuristic", run.scope, dict(x=1), 5, lambda: 6)
        run.interrupt("cancelled", 7)
        run.receive("relaxation", run.scope, dict(row=0), 8, lambda: 9)
        self.assertEqual(run.upper, 1080)
        self.assertIsNone(run.lower)
        self.assertEqual([e["status"] for e in run.events if "status" in e],
                         ["foreign", "rejected", "verified", "historical"])
        self.assertEqual(replay(ledger(), run.report()), run.report())

    def test_reserve_and_slow_verification(self):
        for arrival, finish, accepted in ((79999999, 99999999, True), (80000000, 80000001, False),
                                          (79999999, 100000000, False)):
            with self.subTest(at=arrival, done=finish):
                run = ledger()
                run.receive("heuristic", run.scope, dict(x=1), 0, lambda: 1)
                run.receive("relaxation", run.scope, dict(row=0), arrival, lambda: finish)
                self.assertEqual(run.lower, 1030 if accepted else None)
                self.assertEqual(run.upper, 1080)
                self.assertEqual(run.stop, None if accepted else "timeout")
                self.assertEqual(replay(ledger(), run.report()), run.report())

    def test_replay_checks_event_order_and_witness(self):
        run = ledger()
        run.receive("heuristic", run.scope, dict(x=1), 100, lambda: 110)
        for edits in (dict(payload=dict(x=2)), dict(finished_ns=99), dict(status="foreign")):
            forged = run.report()
            forged["events"][0].update(edits)
            with self.assertRaises(Diagnostic):
                replay(ledger(), forged)
        forged = run.report()
        forged["curve"][0]["upper"] = 0
        with self.assertRaisesRegex(Diagnostic, "E_REPLAY"):
            replay(ledger(), forged)

    def test_zero_budget_and_bad_policy(self):
        for args in ((1, 2, 3), (-1, 0, 3), (1, 0, True)):
            with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
                Budget(*args)
        self.assertEqual(trial(request(wall_ms=0, reserve_ms=0))["summary"]["stop"], "timeout")
        with self.assertRaisesRegex(Diagnostic, "E_QUALITY"):
            trial(dict(request(), quality=dict(reference="solver", tolerance=1)))


class AllocationPortfolio(TestCase):
    def test_distinct_sources_can_stop_before_network(self):
        req = request()
        result = trial(req)
        s = result["summary"]
        self.assertEqual(s["stop"], "quality", result["worker"]["error"])
        self.assertEqual(s["providers"], dict(lower="prices", upper="greedy"))
        self.assertEqual(s["pending"], ["network"])
        self.assertEqual(s["lower_pair"], [8, 1])
        self.assertEqual(s["upper_pair"], [8, 2])
        self.assertGreater(s["first_feasible_ns"], 0)
        self.assertLessEqual(s["first_feasible_ns"], s["elapsed_ns"])
        self.assertEqual(s["release"], "withheld")
        with patch("library.allocation.study.run", side_effect=AssertionError):
            self.assertEqual(trial(req, saved=result), result)
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            trial(dict(req, case="repair2"), saved=result)

    def test_capacity_prices_against_exhaustion(self):
        for case in DATA["scenarios"]:
            s = snapshot(DATA, case)
            exact = enumerate_allocations(original(s))
            if exact["score"] is not None:
                for p in [price_witness(s)["price"], 0, 1, 7, 100]:
                    self.assertLessEqual(price_bound(s, dict(price=p)).lower, encode(s, exact["score"]))
        with self.assertRaisesRegex(Diagnostic, "E_UNKNOWN"):
            price_bound(s, dict(price=100, lower=5000))

    def test_shared_curve_and_rechecked_network(self):
        req = request(case="repair2")
        result = trial(req)
        s = result["summary"]
        self.assertEqual(s["stop"], "optimal")
        self.assertEqual([(e["lower"], e["upper"]) for e in s["curve"]], [(None, 101), (72, 101), (100, 100)])
        self.assertEqual(s["upper_pair"], [14, 2])
        with patch("library.allocation.model.solve", side_effect=AssertionError):
            self.assertEqual(trial(req, saved=result), result)
        forged = deepcopy(result)
        report = forged["worker"]["state"]["report"]
        report["ledger"]["events"][-1]["payload"]["evidence"]["flow"][0] -= 1
        forged["digest"] = identity("trial.v1", [forged["task"], forged["worker"]])
        with self.assertRaisesRegex(Diagnostic, "E_REPLAY"):
            trial(req, saved=forged)

    def test_failed_heuristic_is_not_infeasibility(self):
        result = trial(request(case="late"))
        state = result["worker"]["state"]
        self.assertEqual(state["timing"]["attempts"][0]["status"], "failed")
        self.assertEqual(result["summary"]["stop"], "infeasible")
        self.assertEqual(result["summary"]["curve"][-1]["source"], "network")

    def test_limited_direct_search_preserves_plan(self):
        req = dict(request(mode="direct"), enumeration_cap=2)
        report = trial(req)
        self.assertEqual(report["summary"]["stop"], "exhausted")
        self.assertIsNone(report["summary"]["lower"])
        self.assertEqual(report["summary"]["upper_pair"], [8, 2])
        self.assertEqual(report["worker"]["state"]["timing"]["attempts"][-1]["diagnostic"]["code"], "E_BUDGET")

    def test_real_worker_interruptions(self):
        # A zero-size cap must fail preflight. A 1ms limit exercises process termination.
        for req, callback, reason in ((request(memory_bytes=1), None, "memory_limit"),
                                      (request(wall_ms=1, reserve_ms=0), None, "timeout"),
                                      (request(), iter([False, True]).__next__, "cancelled")):
            result = trial(req, cancelled=callback)
            self.assertEqual(result["summary"]["stop"], reason)
            self.assertIsNone(result["summary"]["point"])
            self.assertEqual(trial(req, saved=result), result)

    def test_worker_memory_preflight_before_dense_expansion(self):
        data = generate(DATA, dict(orders=60, buckets=10, eligible=480), 123)
        req = dict(request(case="generated", memory_bytes=64*1024*1024), data=data,
                   quality=dict(reference="absolute", tolerance=0))
        result = trial(req)
        self.assertEqual(result["summary"]["stop"], "memory_limit", result["worker"]["error"])
        self.assertEqual(result["summary"]["providers"], dict(lower="prices", upper="greedy"))
        self.assertLess(result["summary"]["lower"], result["summary"]["upper"])
        self.assertEqual(result["worker"]["exit_code"], 73)
        self.assertEqual(trial(req, saved=result), result)

    def test_generator_size_density_and_seed(self):
        for tier in PLAN_SPEC["tiers"]:
            data = generate(DATA, tier, PLAN_SPEC["seed"])
            self.assertEqual(data, generate(DATA, tier, PLAN_SPEC["seed"]))
            self.assertNotEqual(data, generate(DATA, tier, PLAN_SPEC["seed"]+1))
            s = snapshot(data, "generated")
            self.assertEqual(sum(s.allowed(i, j) for i, j in product(range(len(s.orders)), range(len(s.buckets)))),
                             tier["eligible"])
        with self.assertRaisesRegex(Diagnostic, "E_SHAPE"):
            generate(DATA, dict(orders=2, buckets=3, eligible=7), 0)

    def test_historical_binding_is_archive_only(self):
        from library.allocation.study import _study_template
        saved = load(PLAN.parent/"results.json")
        self.assertEqual(_study_template(None), DATA)
        self.assertEqual(_study_template(dict(saved,digest="0"*64)), DATA)
        self.assertEqual(_study_template(saved)["rules"]["BR03"]["source"],
                         "docs/production-case.md#Table 1-1-1")
        changed = deepcopy(DATA)
        changed["rules"]["BR03"]["revision"] = "2"
        with patch("library.allocation.study.load", return_value=changed):
            with self.assertRaisesRegex(Diagnostic,"E_SCOPE"):
                study(PLAN_SPEC,saved)
        saved["runs"][0]["summary"]["upper"] = -1
        with self.assertRaisesRegex(Diagnostic,"E_REPLAY"):
            study(PLAN_SPEC,saved)

    def test_study_retains_failures_and_replays_all_modes(self):
        saved = load(PLAN.parent/"results.json")
        with patch("library.allocation.study.run", side_effect=AssertionError):
            self.assertEqual(study(PLAN_SPEC, saved)["digest"], saved["digest"])
        self.assertTrue(saved["summary"]["calibration"])
        self.assertEqual(saved["summary"]["trials"], 3 * len(MODES))
        self.assertTrue(any(row["summary"]["stop"] == "timeout" and row["summary"]["upper"] is not None
                            for row in saved["runs"]))
        saved["runs"].pop()
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            study(PLAN_SPEC, saved)
