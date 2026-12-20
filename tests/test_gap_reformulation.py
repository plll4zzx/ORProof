"""A change of coordinates must preserve each original ratio obligation."""
from copy import deepcopy
import random
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic, load
from core.semantics import points, source_value
from core.synthesis import reformulation as maps
from core.synthesis.ablation import generate, MODES
from core.synthesis.gap import _search
from core.transforms import fixed
from formal import kernel
from formal.gap import _certify, _module
from frontends import gap_ablation as bench

CAP = load(bench.ROOT/"examples/gap/capacity.json")
COVER = load(bench.ROOT/"examples/gap/cover.json")
LIB = load(bench.CATALOG)


def _run(spec, mode="structure", control="full", rules=64):
    return generate(spec, mode, control, LIB, rules, compare_maps=True)


def _bound(trace, name="initial"):
    return trace["graph"]["nodes"]["apply/"+name]["evidence"]


class TransformController(TestCase):
    def test_off_bypasses_generation_and_transfer(self):
        with patch.object(maps, "propose", side_effect=AssertionError), patch.object(
                fixed, "check", side_effect=AssertionError):
            _, baseline = _run(CAP, control="no_reformulation")
            _, stopped = _run(CAP, rules=1)
        self.assertNotIn("reformulation", baseline["work"])
        self.assertEqual(stopped["work"]["reformulation"], maps.counters())
        with patch.object(maps, "propose", wraps=maps.propose) as propose, patch.object(
                fixed, "check", wraps=fixed.check) as solve:
            _, mapped = _run(CAP)
        self.assertEqual((propose.call_count, solve.call_count), (3, 3))
        self.assertEqual(mapped["work"]["reformulation"]["target_points"], 42)
        self.assertEqual(mapped["work"]["reformulation"]["cold_points"], 75)
        self.assertEqual(mapped["work"]["reformulation"]["transfer_checks"], 159)
        self.assertEqual(baseline["work"]["box_points"], 75)
        with self.assertRaises(Diagnostic):
            _run(CAP, control="no_lookup")

    def test_same_programs_and_guarantee_across_modes(self):
        for spec in (CAP, COVER):
            for mode in MODES:
                plan, trace = _run(spec, mode)
                direct, baseline = _run(spec, mode, "no_reformulation")
                self.assertEqual(plan, direct)
                for key in ("host", "parent", "baseline", "routes", "status", "needs"):
                    self.assertEqual(trace[key], baseline[key])
                for key in ("rule_attempts", "executions", "steps", "comparisons"):
                    self.assertEqual(trace["work"][key], baseline["work"][key])
                self.assertEqual(trace["graph"]["attempts"], baseline["graph"]["attempts"])
                self.assertEqual(trace["graph"]["budget"], 64)

    def test_original_price_and_active_set(self):
        _, trace = _run(CAP)
        lower = _bound(trace)
        mapped = lower["reformulation"]
        plan = mapped["candidate"]["recipe"]
        self.assertEqual((plan["scale"], plan["offset"]), (5, 120))
        self.assertEqual(mapped["report"]["terminal"]["value"], -14)
        self.assertEqual(lower["value"], 50)
        self.assertEqual(lower["witness"]["point"], [10])
        self.assertTrue(source_value(CAP["model"], [10])[0])
        self.assertEqual(trace["baseline"]["upper"], 120)
        self.assertFalse(trace["baseline"]["sufficient"])
        self.assertEqual(_bound(trace, "bound2")["value"], 60)
        # Reversed host order must not exchange the seed and the added scenarios.
        reverse = dict(CAP, seed=["d11"])
        _, other = _run(reverse)
        self.assertEqual(_bound(other, "bound0")["active"], ["d10", "d11"])
        self.assertEqual(_bound(other, "bound0")["value"], 55)

    def test_reject_bad_inverse_changed_constant_and_relaxation(self):
        model = CAP["model"]
        for error in ("inverse", "constant", "omission"):
            proposal = maps.propose(model)
            plan = proposal["recipe"]
            if error == "inverse":
                plan["encode"][0]["offset"] += 1
            elif error == "constant":
                plan["offset"] = 0
            else:
                plan["dropped"] = [["d12", "required"]]
            with patch.object(maps, "propose", return_value=proposal):
                with self.assertRaises(Diagnostic):
                    maps.solve(model, maps.counters(), None)
                _, trace = _run(CAP)
                self.assertEqual(trace["status"], "open")
                self.assertTrue(all("sufficient" not in route["comparison"] for route in trace["routes"]))
        proposal = maps.propose(model)
        with patch.object(maps, "propose", return_value=proposal), self.assertRaisesRegex(Diagnostic, "E_COST"):
            maps.solve(dict(model, constant=11), maps.counters(), None)

    def test_no_bound_on_infeasible_or_negative(self):
        model = deepcopy(CAP["model"])
        model["scenarios"][0]["rows"][0]["rhs"] = 25
        for m in (model, dict(CAP["model"], constant=-200)):
            _, trace = _run(dict(CAP, model=m), "original")
            self.assertEqual(trace["status"], "open")
            self.assertNotIn("value", _bound(trace))
            self.assertEqual(_bound(trace)["missing"], "nonnegative_global_lower")
            self.assertGreater(trace["work"]["reformulation"]["cold_points"], 0)
            report = _bound(trace)["reformulation"]["report"]
            claim = "infeasible" if m is model else "optimal"
            self.assertIn(claim, report["transfer"]["conclusions"])

    def test_integer_rounding_mixed_signs_and_recovery(self):
        # Generate constraints without inspecting solutions; compare both directions independently.
        rng = random.Random(17)
        for _ in range(64):
            rows = [dict(rule="r"+str(j), sense=rng.choice(["le", "ge"]), rhs=rng.randint(-5, 6),
                         coefficients=[rng.randint(-3, 3) for _ in range(2)]) for j in range(3)]
            m = dict(CAP["model"], variables=[dict(name=k, lo=-3, hi=3) for k in ("x", "y")],
                     scenarios=[dict(name="s", rows=rows)], constant=7, objective=[-6, 9])
            recipe = maps.propose(m)["recipe"]
            _, raw, _ = fixed.derive(maps._encode(m), maps._encode(recipe))
            target = fixed.read(raw)
            expected = {p: source_value(m, p)[1] for p in points(m) if not source_value(m, p)[0]}
            recovered = {}
            for p in points(target):
                failed, cost = source_value(target, p)
                if not failed:
                    x = tuple(fixed._apply(recipe["decode"], p))
                    self.assertEqual(fixed._apply(recipe["encode"], x), list(p))
                    recovered[x] = cost*recipe["scale"]+recipe["offset"]
            self.assertEqual(expected, recovered)

    def test_timeout_keeps_unpaired_denominator(self):
        report = bench.experiment([CAP, COVER], compare_maps=True, wall_ms=0)
        e = report["evidence"]
        self.assertEqual(e["manifest"]["reformulation"], maps.POLICY)
        self.assertEqual(len(e["cells"]), 12)
        self.assertEqual(len(e["summary"]["reformulation"]), 6)
        for row in e["summary"]["reformulation"]:
            self.assertIsNone(row["agreement"])
            self.assertEqual((row["mapped"], row["direct"]), ("timeout", "timeout"))


class KernelTransfer(TestCase):
    def test_negative_target_and_lean_conversion(self):
        spec = dict(CAP, seed=["d11"])
        _, trace = _run(spec, "original")
        certified = _certify(spec, trace)
        axioms = certified["proof"]["axioms"]
        self.assertEqual(certified["status"], "proved")
        self.assertIn("ORProof.Gap.recovered", axioms)
        for name in ("initial", "bound0", "bound2"):
            prefix = certified["proof"]["leaves"][name]
            for suffix in ("Map", "Rebuild", "Meaning", "Projection", "Recovery", "Converted", "TargetBest",
                           "Optimal"):
                self.assertIn(prefix+suffix, axioms)
        self.assertIn("selectedRatio", axioms)

    def test_forged_recovery_and_fee_fail_inside_lean(self):
        trace = _search(CAP, actions=[], budget=3, reformulate=True)
        _certify(CAP, trace)
        for error in ("inverse", "constant"):
            fake = deepcopy(trace)
            recipe = _bound(fake)["reformulation"]["candidate"]["recipe"]
            if error == "inverse":
                recipe["decode"][0]["offset"] -= 1
            else:
                recipe["offset"] -= 1
            source, names, _, _, _ = _module(CAP, fake)
            status, _, log = kernel.check_module(kernel.ROOT, source, names)
            self.assertNotEqual(status, "accepted")
            self.assertIn("decide", log)
