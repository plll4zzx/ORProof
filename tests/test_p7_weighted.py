"""Weighted coverage uses the same ratio contract but a different original model."""
from copy import deepcopy
from fractions import Fraction
from unittest import TestCase

from core.math import Diagnostic, load
from core.program import lower, replay, run
from formal import vector
from frontends.program_text import parse
from tests.p7.unweighted import D, MATCH, ROOT, TWICE, inputs
from tests.p7.weighted import (DUAL, LIB, MODEL, SOURCE, TASK, W, check_path, compare,
                               rational, sweep, threshold_run, triangle)


class Weighted(TestCase):
    def test_frozen_weighted_program_and_conditional_rounding(self):
        result = sweep()
        self.assertEqual(result["frozen"]["status"], "unchanged")
        self.assertEqual(result["instances"], 5422)
        self.assertEqual(result["paths"], 22486)
        self.assertEqual(result["grid"]["checks"], 183988)
        self.assertEqual(result["grid"]["specialized_runs"], 121)
        self.assertEqual(result["grid"]["optimum"], "not_assumed")
        proof, rounded = result["dual"], result["rounding"]
        self.assertEqual(proof["program_theorem"], "proved")
        self.assertEqual(proof["graph"]["scope"]["subject"], DUAL.bind(TASK).id)
        self.assertEqual(proof["graph"]["scope"]["contract"], rounded["contract"])
        self.assertEqual(proof["graph"]["scope"]["problem"], rounded["problem"])
        self.assertEqual(proof["receipt"]["translations"]["python_to_lean"], "open")
        self.assertEqual(rounded["status"], "accepted")
        self.assertEqual(rounded["program_family"], "open")
        self.assertIn("solver_termination", rounded["open"])
        for item, root in [(rounded, "Half.certified"), (proof, "checkedVector")]:
            self.assertIn(root, item["axioms"])
            self.assertNotIn("sorryAx", str(item["axioms"]))
        sample = result["triangle"]
        self.assertEqual(sample["comparisons"], 8)
        self.assertEqual(sample["lp"]["bound"], {"rat": [9, 4]})
        self.assertEqual(sample["round_run"]["exit"]["objective"], {"rat": [9, 2]})
        self.assertEqual(sample["dual_run"]["exit"]["objective"], {"rat": [5, 2]})

    def test_zero_equal_and_extreme_fractional_costs(self):
        for w in ((0, 0), (0, Fraction(7, 11)), (Fraction(2, 3), Fraction(2, 3)),
                  (Fraction(1, 10**30+1), Fraction(10**30, 7))):
            row, = compare(2, ((0, 1),), w)["paths"]
            self.assertEqual(rational(row["prices"][0]), min(w))
            self.assertEqual(row["x"], [int(t == min(w)) for t in w])
        empty, = compare(0, (), ())["paths"]
        self.assertEqual(empty["actions"], [])
        self.assertEqual(empty["prices"], [])

    def test_min_to_max_breaks_balance_and_generated_theorem(self):
        bad = lower(MODEL, parse(SOURCE.replace("min(du, dv)", "max(du, dv)"))[0])
        trace = run(bad, TASK, MODEL.bind(load(W/"single.json")))
        self.assertEqual(trace["status"], "counterexample")
        self.assertEqual(trace["exit"]["objective"], {"rat": [100, 1]})
        with self.assertRaisesRegex(AssertionError, "invariant"):
            check_path(trace, ((0, 1),), (1, 100), 1)
        graph, _ = vector.generate(DUAL, TASK, LIB)
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            vector.verify(bad, TASK, LIB, graph)
        fresh = vector.verify(bad, TASK, LIB)
        self.assertEqual(fresh["program_theorem"], "open")
        self.assertEqual(fresh["library_errors"][0]["file"], "p7/Raise.lean")

    def test_fractional_feasibility_alone_and_broken_prices(self):
        instance = MODEL.bind(load(W/"single.json"))
        trace = threshold_run(instance, [Fraction(1), Fraction(1)])
        self.assertEqual(trace["status"], "counterexample")
        witness = load(ROOT/"examples/research/routes.json")[0]["witness"]
        for value, error in [(1, "E_DUAL"), (0, "E_OPTIMUM")]:
            altered = deepcopy(witness)
            altered["dual"][0] = value
            with self.assertRaisesRegex(Diagnostic, error):
                triangle(altered)
        equal = MODEL.bind(dict(inputs(2, ((0, 1),)), w=[1, 1]))
        exact = threshold_run(equal, [Fraction(1, 2)]*2)
        self.assertEqual(exact["output"]["point"]["x"], [1, 1])

    def test_unweighted_guarantee_fails_on_original_cost(self):
        instance = MODEL.bind(load(W/"single.json"))
        old = lower(MODEL, parse((D/"matching.orp").read_text(encoding="utf8"))[0])
        self.assertNotEqual(old.bind(TASK).id, MATCH.bind(TWICE).id)
        for program, status, value in [(old, "counterexample", 101), (DUAL, "execution_checked", 1)]:
            result = run(program, TASK, instance)
            self.assertEqual(result["status"], status)
            self.assertEqual(result["exit"]["objective"], {"rat": [value, 1]})
            self.assertEqual(result["exit"]["goals"][0]["value"], {"rat": [1, 1]})
            self.assertEqual(replay(program, TASK, instance, result), result)
        with self.assertRaisesRegex(Diagnostic, "E_ASSUMPTION"):
            MODEL.bind(dict(load(W/"single.json"), w=[-1, 1]))

    def test_rational_objective_and_auxiliary_state(self):
        source = vector.definitions(DUAL, TASK)
        self.assertIn("0 < p.scale", source)
        self.assertIn("v2 : Nat → Int", source)
        self.assertIn("0 ≤ cost p y ∧", source)
        self.assertIn("2 * cost p y", source)
