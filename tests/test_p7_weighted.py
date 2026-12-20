"""Weighted coverage uses the same ratio contract but a different original model."""
from unittest import TestCase

from core.analysis import declare_analysis
from core.contracts import declare_contract
from core.math import Diagnostic, load
from core.problem import declare
from core.program import lower, replay, run
from formal import vector
from frontends.program_text import parse
from tests.p7.unweighted import D, MATCH, TWICE

W = D.parent/"weighted"
MODEL = declare(load(W/"model.json"))
TASK = declare_analysis(declare_contract(MODEL, load(D/"twice.json")), load(W/"offline.json"))
SOURCE = (W/"dual.orp").read_text(encoding="utf8")
DUAL = lower(MODEL, parse(SOURCE)[0])


class Weighted(TestCase):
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
