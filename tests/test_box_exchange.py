"""R34. Check bounds against exhaustive optima, then try to forge the archive."""
from copy import deepcopy
from fractions import Fraction
from itertools import product
from pathlib import Path
from unittest import TestCase

from core.backends.exchange import SCHEMA, decision, region, run
from core.backends.portfolio import Budget, Checked, Portfolio, exact_quality, replay
from core.math import Diagnostic, canonical, identity, load
from core.problem import declare
from core.search.proofs import bundle
from formal.kernel import ROOT, check_module, lake

EX = Path(__file__).resolve().parents[1] / "examples"
PLAN = load(EX / "portfolio/boxes.json")
PACK = declare(load(EX / "knapsack.json")).bind(load(EX / "items.json"))
JOBS = declare(load(EX / "two_machines.json")).bind(load(EX.parent / "legacy/models/five_jobs.json"))


def replay_run(instance, plan, saved):
    return run(instance, plan, saved=saved, expect=identity(SCHEMA, saved))


def policy(reference, tolerance):
    return dict(reference=reference, tolerance=canonical(tolerance))


class ExactExchange(TestCase):
    def test_audited_integer_comparisons(self):
        built = lake(ROOT, "build", "ORProof.Portfolio", "ORProof.Audit")
        self.assertEqual(built.returncode, 0, built.stdout)
        names = ["ORProof.Portfolio." + name for name in ("fixedMin", "fixedMax", "optimumMin", "optimumMax")]
        source = "import ORProof.Portfolio\nimport ORProof.Audit\n"
        source += "".join(f"run_cmd ORProof.audit `{name}\n" for name in names)
        status, _, log = check_module(ROOT, source, names)
        self.assertEqual(status, "accepted", log)

    def test_all_intermediate_optima_obey_promised_error(self):
        for direction, reference, eps, left, right in product(
                ("minimize", "maximize"), ("absolute", "incumbent", "optimum"),
                (Fraction(0), Fraction(1, 5), Fraction(1), Fraction(5, 3)), range(-2, 8), range(-2, 8)):
            if left > right:
                continue
            lo, hi = Fraction(left, 3), Fraction(right, 3)
            result = exact_quality(policy(reference, eps), lo, hi, direction)
            witness, dual = (lo, hi) if direction == "maximize" else (hi, lo)
            factor = {"absolute": 1, "incumbent": witness, "optimum": dual}[reference]
            self.assertEqual(result["reached"], (reference == "absolute" or lo >= 0) and hi-lo <= eps*factor)
            if result["reached"]:
                for i in range(left*2, right*2+1):
                    optimum = Fraction(i, 6)
                    base = optimum if reference == "optimum" else factor
                    self.assertLessEqual(abs(optimum-witness), eps*base)

    def test_maximization_quality_is_not_negated_minimization(self):
        lo, hi = Fraction(2, 3), Fraction(5, 6)
        for reference, eps in (("absolute", Fraction(1, 6)), ("optimum", Fraction(1, 5)),
                               ("incumbent", Fraction(1, 4))):
            result = exact_quality(policy(reference, eps), lo, hi, "maximize")
            self.assertEqual((result["scale"], result["left"]), (6, result["right"]))
            smaller = policy(reference, eps-Fraction(1, 10**25))
            self.assertFalse(exact_quality(smaller, lo, hi, "maximize")["reached"])
        with self.assertRaisesRegex(Diagnostic, "E_CONFLICT"):
            exact_quality(PLAN["quality"], hi, lo, "maximize")

    def test_wrong_direction_conflicts_and_tied_sources(self):
        def make():
            return Portfolio("original", policy("absolute", 0), Budget(5, 1, 1), {
                "point": lambda p: Checked(lower=3, point=p, direction="maximize"),
                "other": lambda p: Checked(lower=3, point=p, direction="maximize"),
                "min": lambda p: Checked(lower=7),
                "dual": lambda p: Checked(upper=p, direction="maximize"),
                "empty": lambda p: Checked(infeasible=True, direction="maximize")
            }, direction="maximize")

        ledger = make()
        for i, name in enumerate(("min", "point", "other", "dual")):
            ledger.receive(name, ledger.scope, i, i, lambda: i)
        report = ledger.report()
        self.assertEqual(report["events"][0]["diagnostic"]["code"], "E_DIRECTION")
        self.assertEqual((report["point"], report["providers"]["lower"], report["stop"]), (1, "point", "optimal"))
        self.assertEqual(replay(make(), report), report)
        for name in ("empty", "dual"):
            ledger = make()
            ledger.receive("point", ledger.scope, 1, 0, lambda: 0)
            with self.assertRaisesRegex(Diagnostic, "E_CONFLICT"):
                ledger.receive(name, ledger.scope, 2, 1, lambda: 2)

    def test_local_bound_foreign_model_and_bad_decisions_rejected(self):
        proof = bundle(PACK, [dict(rule="interval", box=[[0, 0]]*5)], 0)
        for model, code in ((PACK, "E_REGION"), (JOBS, "E_SCOPE")):
            with self.assertRaisesRegex(Diagnostic, code):
                region(model, proof)
        for point in (dict(x=[1]*5), dict(x=[0]*5, lower=15), dict(x=[True]*5)):
            with self.assertRaises(Diagnostic):
                decision(PACK, point)

    def test_original_witness_and_independent_cover(self):
        for instance, key, status in ((PACK, "x", "optimal"), (JOBS, "m", "quality")):
            result = run(instance, PLAN)
            self.assertEqual(result["stop"], status)
            self.assertNotEqual(result["providers"]["lower"], result["providers"]["upper"])
            values = [instance.evaluate({key: p}) for p in product((0, 1), repeat=5)]
            best = max if instance is PACK else min
            opt = best(v.objective for v in values if v.feasible)
            for row in result["curve"]:
                if row["lower"] is not None:
                    self.assertLessEqual(row["lower"], opt)
                if row["upper"] is not None:
                    self.assertGreaterEqual(row["upper"], opt)
            self.assertLessEqual(abs(instance.evaluate(result["point"]).objective-opt)*5, opt)
            self.assertEqual(replay_run(instance, PLAN, result), result)
        self.assertEqual(result["pending"], ["more", "fine"])

    def test_fractional_nonlinear_objective_and_signed_domains(self):
        model = load(EX / "search/ties.json")
        model["decisions"]["x"] = dict(type="Int", domain=[-2, 3])
        model["objective"] = ["*", {"rat": [1, 7]}, ["-", ["*", "x", "x"], 3]]
        plan = dict(PLAN, quality=policy("absolute", 0))
        for direction, optimum in (("maximize", 6), ("minimize", -3)):
            instance = declare(dict(model, direction=direction)).bind({})
            result = run(instance, plan)
            self.assertEqual(result["stop"], "optimal")
            self.assertEqual(result["lower"], canonical(Fraction(optimum, 7)))
            self.assertEqual(replay_run(instance, plan, result), result)

    def test_no_point_is_not_infeasible(self):
        instance = declare(load(EX / "search/impossible.json")).bind({})
        result = run(instance, PLAN)
        self.assertEqual([a["status"] for a in result["attempts"]], ["rejected", "verified"])
        self.assertEqual(result["events"][0]["diagnostic"]["code"], "E_NO_POINT")
        self.assertEqual(result["stop"], "infeasible")
        self.assertEqual(replay_run(instance, PLAN, result), result)

    def test_shared_reserve_and_post_verification_timeout(self):
        plan = dict(PLAN, window=dict(wall_ms=2, reserve_ms=1))
        for ticks, count in (([0, 1000000], 0), ([0, 1, 2, 3, 1000000], 1),
                             ([0, 1, 2, 3, 4, 1000000, 1000001], 2),
                             ([0, 1, 2, 3, 4, 5, 2000000], 2)):
            result = run(PACK, plan, clock=iter(ticks).__next__)
            self.assertEqual((result["stop"], len(result["attempts"])), ("timeout", count))
            self.assertEqual(result["lower"], 7 if count else None)
            self.assertIsNone(result["upper"])
            if count == 2:
                self.assertEqual(result["attempts"][-1]["status"], "late")
            self.assertEqual(replay_run(PACK, plan, result), result)

    def test_external_pin_and_recomputed_archive(self):
        result = run(PACK, PLAN)
        for changed in (dict(PLAN, revision="later"), dict(PLAN, sources=PLAN["sources"][::-1])):
            with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                replay_run(PACK, changed, result)
        for edit in (lambda r: r["events"].pop(0), lambda r: r["timings"].pop(),
                     lambda r: r["attempts"][0].update(used=0),
                     lambda r: r["events"][0].update(payload=dict(x=[0]*5)),
                     lambda r: r["curve"][-1].update(upper=14)):
            forged = deepcopy(result)
            edit(forged)
            with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                run(PACK, PLAN, saved=forged, expect=identity(SCHEMA, result))
            with self.assertRaisesRegex(Diagnostic, "E_REPLAY|E_TIME"):
                replay_run(PACK, PLAN, forged)

    def test_reject_invalid_budget_and_source_roster(self):
        source = PLAN["sources"][0]
        for rows in ([], [source, source], [dict(source, limit=True)], [dict(source, limit=4097)],
                     [dict(source, kind="solver_status")]):
            with self.assertRaises(Diagnostic):
                run(JOBS, dict(PLAN, sources=rows))
        with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
            run(JOBS, dict(PLAN, window=dict(wall_ms=1, reserve_ms=2)))
