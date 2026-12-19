"""P4-03. Exact LP witnesses, scope-safe transfer and independent kernel replay."""
from copy import deepcopy
from fractions import Fraction
from itertools import product
from random import Random
from unittest import TestCase
from unittest.mock import patch

from core.contracts import check_exit
from core.math import Diagnostic, canonical, load
from core.math.linear import LinearProgram, check, dot
from core.problem import declare
from core.search.proofs import bundle, replay
from core.search.relaxation import derive, verify_step
from formal.kernel import ROOT, check_module
from formal.relaxation import _source, verify
from tests.test_regions import EX, OLD, JOBS, PACK, contract

COVER = declare(load(EX / "lp/cover.json")).bind({})
WITNESS = load(EX / "lp/cover.witness.json")
POINT = load(EX / "lp/cover.point.json")
STEP = derive(COVER).step(WITNESS)


def rat(a, b):
    return {"rat": [a, b]}


def shifted(cost, op="<=", lhs=None, rhs=3):
    spec = dict(schema="orproof.problem.v1", params={}, decisions=dict(x=dict(type="Int", domain=[-2, 3])),
                assumptions=[], constraints=[[op, lhs or ["*", 2, "x"], rhs]],
                direction="maximize", objective=cost)
    return declare(spec).bind({})


class Relaxation(TestCase):
    def test_legacy_dual_and_primal_are_distinct(self):
        raw = load(OLD / "models/cover.lp.json")
        old = load(OLD / "models/cover.witness.json")
        lp = LinearProgram.read(dict(raw, offset=0))
        primal = canonical(tuple(map(Fraction, old["x"])))
        dual = canonical(tuple(map(Fraction, old["y"])))
        self.assertEqual(check(lp, dict(dual=dual)).lower, Fraction(2, 3))
        self.assertIsNone(check(lp, dict(primal=primal)).lower)
        self.assertEqual(check(lp, dict(primal=primal, dual=dual)).record()["status"], "optimal")
        self.assertEqual(check(lp, dict(primal=[1, 1], dual=dual)).record()["status"], "bounded")
        with self.assertRaisesRegex(Diagnostic, "E_DUAL"):
            verify_step(COVER, dict(STEP, witness=dict(primal=primal)))
        with self.assertRaisesRegex(Diagnostic, "E_EXACT"):
            LinearProgram(((1.25,),), (1,), (1,), 0)

    def test_fractional_cover_to_integer_exit_without_enumeration(self):
        kernel = verify(COVER, STEP)
        self.assertEqual(kernel["status"], "kernel_bound_checked", kernel.get("log"))
        self.assertEqual(kernel["transfer"]["lp"]["lower"], rat(2, 3))
        self.assertEqual(kernel["transfer"]["rounding"], "ceil")
        self.assertEqual(kernel["transfer"]["bound"], 1)
        self.assertEqual(set(kernel["axioms"]), {"mapOK", "gapIdentity", "lpBound", "transferred",
                                                 "checkedNode", "primalOK", "tightLP"})
        self.assertNotIn("sorryAx", str(kernel["axioms"]))
        alone = replay(COVER, bundle(COVER, [STEP], 0))
        self.assertEqual(alone["bounds"], dict(lower=1, upper=None))
        self.assertEqual(alone["conclusion"], "unknown")
        self.assertIsNone(alone["point"])
        with self.assertRaisesRegex(Diagnostic, "E_TYPE"):
            replay(COVER, bundle(COVER, [STEP, dict(rule="point", point={"x": WITNESS["primal"]})], 0))
        proof = bundle(COVER, [STEP, dict(rule="point", point=POINT)], 0, close=True)
        out = dict(kind="solution", point=POINT, certificate=proof)
        with patch("core.contracts.check.decision_domain", side_effect=AssertionError("enumeration")):
            result = check_exit(contract(COVER), COVER, out, limit=1)
        self.assertEqual(result["conclusion"], "optimal")
        self.assertEqual(result["objective"], 1)

    def test_node_cover_and_prune_must_keep_ties(self):
        left = derive(COVER, [[0, 0], [0, 1]]).step(dict(dual=[1, 0, 1, 0]))
        right = derive(COVER, [[1, 1], [0, 1]]).step(dict(dual=[0]*4))
        rows = [dict(rule="point", point=POINT), left, right, dict(rule="prune", bound=2, incumbent=0),
                dict(rule="cover", box=STEP["box"], axis=0, children=[1, 3])]
        self.assertEqual(replay(COVER, bundle(COVER, rows, 4, close=True))["bounds"], dict(lower=1, upper=1))
        with self.assertRaisesRegex(Diagnostic, "E_PRUNE"):
            replay(COVER, bundle(COVER, rows, 4, goal="all"), goal="all")
        with self.assertRaisesRegex(Diagnostic, "E_REGION"):
            replay(COVER, bundle(COVER, rows, 1))
        with self.assertRaisesRegex(Diagnostic, "E_MAPPING"):
            verify_step(COVER, dict(right, box=STEP["box"]))

    def test_changed_mapping_and_missing_premises(self):
        for k in ("sign", "direction", "instance", "problem", "columns", "rows", "region", "integral"):
            step = deepcopy(STEP)
            step["mapping"][k] = "changed"
            with self.subTest(field=k), self.assertRaisesRegex(Diagnostic, "E_MAPPING"):
                replay(COVER, bundle(COVER, [step], 0))
        for k in ("offset", "A", "b", "c"):
            wrong = deepcopy(STEP)
            wrong["mapping"]["lp"][k] = 17
            with self.assertRaisesRegex(Diagnostic, "E_MAPPING"):
                verify_step(COVER, wrong)
        for key in ("columns", "rows", "lp"):
            wrong = deepcopy(STEP)
            del wrong["mapping"][key]
            with self.assertRaisesRegex(Diagnostic, "E_MISSING"):
                verify_step(COVER, wrong)
        with self.assertRaisesRegex(Diagnostic, "E_MAPPING"):
            verify_step(PACK.problem.bind(dict(n=2, capacity=1, w=[1, 2], v=[3, 4])), STEP)

    def test_malformed_witnesses(self):
        for witness, code in [
                ({"dual": [1, 1, 0, 0]}, "E_DUAL"), ({"dual": [-1, 0, 0, 0]}, "E_DUAL"),
                ({"dual": [0]*3}, "E_DIMENSION"), ({"dual": [True]*4}, "E_TYPE"),
                ({"dual": [0.0]*4}, "E_TYPE"), ({"dual": [rat(1, 0)]*4}, "E_ZERO"),
                (dict(WITNESS, primal=[0, 0]), "E_PRIMAL"), (dict(WITNESS, primal=[-1, 1]), "E_PRIMAL"),
                (dict(WITNESS, status="optimal"), "E_WITNESS")]:
            with self.subTest(witness=witness), self.assertRaisesRegex(Diagnostic, code):
                verify_step(COVER, dict(STEP, witness=witness))

    def test_original_maximization_and_independent_dual_only(self):
        step = derive(PACK).step(load(EX / "lp/pack.witness.json"))
        report = verify(PACK, step)
        self.assertEqual(report["status"], "kernel_bound_checked", report.get("log"))
        self.assertEqual(report["transfer"]["lp"]["lower"], rat(-15, 1))
        self.assertEqual(report["transfer"]["bound"], 15)
        del step["witness"]["primal"]
        checked = verify_step(PACK, step)
        self.assertIsNone(checked.checked.upper)
        self.assertEqual(checked.checked.slack[-1], 2)
        proof = bundle(PACK, [step, dict(rule="point", point=load(EX / "pack.point.json"))], 0, close=True)
        self.assertEqual(replay(PACK, proof)["bounds"], dict(lower=15, upper=15))

    def test_shift_offset_and_rounding(self):
        box = [[-1, 2]]
        for cost, dual, expected, raw in (
                (["-", ["*", 5, "x"], 3], rat(5, 2), 4, Fraction(9, 2)),
                (["-", ["*", rat(5, 2), "x"], rat(1, 3)], rat(5, 4), Fraction(41, 12), Fraction(41, 12)),
                (["-", ["*", 5, "x"], 9], rat(5, 2), -2, Fraction(-3, 2))):
            i = shifted(cost)
            step = derive(i, box).step(dict(dual=[dual, 0], primal=[rat(5, 2)]))
            checked = verify_step(i, step)
            self.assertEqual((checked.bound, checked.raw), (expected, raw))
            report = verify(i, step)
            self.assertEqual(report["status"], "kernel_bound_checked", report.get("log"))
            for x in range(-1, 3):
                actual = i.evaluate(dict(x=x))
                if actual.feasible:
                    self.assertLessEqual(actual.objective, checked.bound)

    def test_strict_inequality_equality_and_empty_dimensions(self):
        box = [[-1, 2]]
        strict = shifted("x", "<", ["*", rat(3, 2), "x"], rat(9, 4))
        equal = shifted("x", "==", "x", 1)
        empty = PACK.problem.bind(dict(n=0, capacity=0, w=[], v=[]))
        for i, node, w, expected in [(strict, box, dict(dual=[rat(1, 6), 0]), 1),
                                     (equal, box, dict(dual=[1, 0, 0]), 1),
                                     (empty, None, dict(dual=[0], primal=[]), 0)]:
            step = derive(i, node).step(w)
            report = verify(i, step)
            self.assertEqual(report["status"], "kernel_bound_checked", report.get("log"))
            self.assertEqual(report["transfer"]["bound"], expected)
            self.assertEqual("tightLP" in report["axioms"], "primal" in w)

    def test_non_affine_inputs_not_silently_dropped(self):
        for i in (JOBS, shifted(["*", "x", "x"]), shifted("x", lhs=["*", "x", "x"])):
            with self.assertRaisesRegex(Diagnostic, "E_AFFINE"):
                derive(i)

    def test_every_cover_and_pack_assignment_maps_to_same_cost(self):
        for i in (PACK, COVER):
            model = derive(i)
            for x in product((0, 1), repeat=len(model.box)):
                original = i.evaluate(dict(x=x))
                lp = model.lp
                self.assertEqual(original.feasible, all(dot(a, x) >= b for a, b in zip(lp.matrix, lp.rhs)))
                self.assertEqual(original.objective, model.sign * (lp.offset + dot(lp.costs, x)))

    def test_kernel_rejects_bad_gap_and_shift_even_after_host_check(self):
        source, names, _ = _source(COVER, verify_step(COVER, STEP))
        for before, after, theorem in (
                ("- (2 : Int) * t =", "- (3 : Int) * t =", "gapIdentity"),
                ("x j - shift j", "x j - shift j + 1", "mapOK")):
            self.assertIn(before, source)
            status, _, log = check_module(ROOT, source.replace(before, after), names)
            self.assertNotEqual(status, "accepted")
            self.assertIn("sorryAx", log.split("ORPROOF_AXIOMS " + theorem, 1)[1].splitlines()[0])

    def test_kernel_timeout_keeps_host_result_separate(self):
        with patch("formal.relaxation.build", side_effect=RuntimeError("offline")):
            r = verify(COVER, STEP)
        self.assertEqual(r["status"], "unknown")
        self.assertEqual(r["transfer"]["bound"], 1)

    def test_signed_rational_boxes_against_all_integer_points(self):
        rng = Random(403)
        for _ in range(80):
            sign = rng.choice((-1, 1))
            weights = [Fraction(rng.randint(-5, 5), rng.randint(1, 4)) for _ in range(3)]
            bias = Fraction(rng.randint(-7, 7), rng.randint(1, 5))
            spec = dict(schema="orproof.problem.v1", params=dict(a=["Vec", 3, "Rat"]),
                        decisions=dict(x=dict(type=["Vec", 3, "Int"], domain=[-3, 3])),
                        assumptions=[], constraints=[],
                        direction="minimize" if sign == 1 else "maximize",
                        objective=["+", canonical(bias), ["sum", "i", 3,
                                   ["*", ["at", "a", "i"], ["at", "x", "i"]]]])
            instance = declare(spec).bind(dict(a=canonical(weights)))
            node = [sorted([rng.randint(-3, 3), rng.randint(-3, 3)]) for _ in weights]
            dual = [max(0, -sign*w) for w in weights]
            primal = [hi-lo if y else 0 for (lo, hi), y in zip(node, dual)]
            model = derive(instance, node)
            verified = verify_step(instance, model.step(dict(primal=primal, dual=canonical(dual))))
            values = []
            for x in product(*(range(lo, hi+1) for lo, hi in node)):
                z = tuple(v-lo for v, (lo, _) in zip(x, node))
                value = instance.evaluate(dict(x=x)).objective
                self.assertEqual(model.lp.offset + dot(model.lp.costs, z), sign*value)
                values.append(value)
            self.assertEqual(verified.bound, (min if sign == 1 else max)(values))
            self.assertEqual(verified.checked.record()["status"], "optimal")
