"""Finite set expansion against direct keyed computations and kernel algebra laws."""
from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction
from io import StringIO
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from checks.finite_semantics import review
from core.finite import expand
from core.math import Diagnostic, load
from core.problem import declare
from formal import kernel
from frontends.finite import main

ROOT = Path(__file__).resolve().parents[1]
MODEL = ROOT/"examples/finite/selection.json"
DATA = ROOT/"examples/finite/selection-data.json"


def instance(report):
    return declare(report["problem"]).bind(report["data"])


class Finite(TestCase):
    def setUp(self):
        self.model, self.data = load(MODEL), load(DATA)

    def test_ordered_selection_all_decisions(self):
        for order in ("ascending", "descending"):
            self.model["sets"]["items"]["order"] = order
            for quota, cap in product(range(4), (0, 3, 4)):
                data = dict(self.data, quota=quota, price_limit=cap)
                result = expand(self.model, data)
                self.assertEqual(review(self.model, data, result)["decisions"], 8)
                keys = sorted([50, 10, 20], reverse=order == "descending")
                self.assertEqual(result["layouts"]["chosen"]["keys"], keys)
                self.assertEqual(result["decisions"], 8)
                prices = dict(data["price"])
                benefits = dict(data["benefit"])
                compiled = instance(result)
                for bits in product(range(2), repeat=3):
                    chosen = [k for k, bit in zip(keys, bits) if bit]
                    decision = compiled.evaluate(dict(chosen=list(bits)))
                    allowed = all(k in prices and prices[k] <= cap for k in chosen)
                    self.assertEqual(decision.constraints, (allowed, bool(chosen), len(chosen) <= quota))
                    self.assertEqual(decision.objective, sum(benefits[k] for k in chosen))
                visits = {result["reads"][g["path"]]["key"]: g["reached"] for g in result["goals"]
                          if result["reads"][g["path"]]["map"] == "price"}
                self.assertEqual(visits[20], 0)
                self.assertGreater(visits[10], 0)

    def test_zero_price_and_missing_key_are_distinct(self):
        result = expand(self.model, self.data)
        compiled = instance(result)
        self.assertTrue(compiled.evaluate(dict(chosen=[1, 0, 0])).feasible)
        self.assertFalse(compiled.evaluate(dict(chosen=[0, 1, 0])).feasible)
        # Even a globally infeasible problem must check a reached missing key.
        self.model["constraints"].insert(0, False)
        self.model["objective"] = ["sum_over", "i", "items", ["get", "price", "i"]]
        with self.assertRaises(Diagnostic) as caught:
            expand(self.model, self.data)
        self.assertEqual((caught.exception.code, caught.exception.path), ("E_KEY", "/objective/3/2"))
        self.assertEqual(caught.exception.actual["bindings"], [["i", "items", 20]])

    def test_empty_quantifiers_check_unexecuted_body_and_preserve_types(self):
        self.model["sets"]["empty"] = dict(keys=[], order="ascending")
        missing = ["get", "price", 20]
        self.model["constraints"] = [[op, "i", "empty", ["<", missing, 1]] for op in ("forall", "exists")]
        for op, unit in (("sum_over", 0), ("product_over", 1)):
            for value, kind in ((missing, "Nat"), (-2, "Int"), ({"rat": [1, 3]}, "Rat")):
                self.model["objective"] = [op, "k", "empty", value]
                result = expand(self.model, self.data)
                self.assertEqual(review(self.model, self.data, result)["feasible"], 0)
                compiled = instance(result)
                self.assertEqual(compiled.problem.objective.kind, kind)
                evaluated = compiled.evaluate(dict(chosen=[1, 0, 1]))
                self.assertEqual((evaluated.constraints, evaluated.objective), ((True, False), unit))
        for op, body in (("forall", 1), ("exists", 1), ("sum_over", False), ("product_over", True)):
            self.model["constraints"] = [[op, "k", "empty", body]]
            with self.assertRaisesRegex(Diagnostic, "E_TYPE"):
                expand(self.model, self.data)

    def test_shadowing_and_rational_products(self):
        self.model["sets"]["other"] = dict(keys=[50, 10], order="descending")
        self.model["objective"] = ["sum_over", "i", "items",
                                   ["+", "i", ["product_over", "i", "other",
                                               ["*", ["get", "benefit", "i"], {"rat": [1, 5]}]]]]
        result = expand(self.model, self.data)
        self.assertEqual(review(self.model, self.data, result)["feasible"], 2)
        self.assertEqual(instance(result).evaluate(dict(chosen=[0]*3)).objective, 80+3*Fraction(12, 25))
        self.assertIn([["i", "items", 20], ["i", "other", 50]],
                      [r["bindings"] for r in result["reads"].values()])

    def test_order_changes_reachability_and_rejects_condition_with_missing_key(self):
        read = ["<=", 0, ["get", "price", 20]]
        self.model["constraints"] = [["exists", "i", "items", ["or", ["==", "i", 10], read]]]
        expand(self.model, self.data)
        self.model["sets"]["items"]["order"] = "descending"
        with self.assertRaisesRegex(Diagnostic, "E_KEY"):
            expand(self.model, self.data)
        self.model["assumptions"] = [read]
        with self.assertRaisesRegex(Diagnostic, "/assumptions/0/2/2: E_KEY"):
            expand(self.model, self.data)

    def test_key_type_name_and_budget_errors(self):
        for keys, order, code in (([10, 10], "ascending", "E_DUPLICATE"), ([10], "host", "E_ORDER"),
                                  ([True], "descending", "E_TYPE"), ([-1], "ascending", "E_RANGE")):
            with self.assertRaisesRegex(Diagnostic, code):
                expand(dict(self.model, sets=dict(items=dict(keys=keys, order=order))), self.data)
        for entries, code in (([[10, 3], [10, 2]], "E_DUPLICATE"), ([[999, 2]], "E_KEY"),
                              ([[False, 5]], "E_TYPE"), ([[20, -1]], "E_RANGE")):
            with self.assertRaisesRegex(Diagnostic, code):
                expand(self.model, dict(self.data, price=entries))
        for obj in ("price", ["get", "price", True], ["get", "price", "quota"],
                    ["at", "price", 0], ["sum_over", "k", "unknown", 1]):
            with self.assertRaises(Diagnostic):
                expand(dict(self.model, objective=obj), self.data)
        for options in (dict(points=7), dict(work=1)):
            with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
                expand(self.model, self.data, **options)
        with patch("core.finite.decision_domain", return_value=(8, iter([]))):
            with self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
                expand(self.model, self.data)
        large = ["sum_over", "i", "items", 1]
        for _ in range(10):
            large = ["sum_over", "i", "items", large]
        with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
            expand(dict(self.model, objective=large), self.data)

    def test_replay_rebuilds_inputs_and_rejects_forged_layout(self):
        before = deepcopy(self.data)
        result = expand(self.model, self.data)
        self.assertEqual(before, self.data)
        self.assertEqual(result["translation_proof"], "open")
        with TemporaryDirectory() as tmp:
            saved, data = Path(tmp)/"result.json", Path(tmp)/"data.json"
            data.write_bytes(DATA.read_bytes())
            def cli(*args):
                with redirect_stdout(StringIO()):
                    return main([str(MODEL), str(data), *map(str, args)])
            self.assertEqual(cli("--output", saved), 0)
            self.assertEqual(cli("--output", saved), 1)
            report = load(saved)
            args = ("--replay", saved, "--expect", report["receipt"])
            self.assertEqual(cli(*args), 0)
            self.assertEqual(cli("--replay", saved, "--expect", "wrong"), 1)
            data.write_bytes(DATA.read_bytes()+b" ")
            self.assertEqual(cli(*args), 1)
            data.write_bytes(DATA.read_bytes())
            report["layouts"]["price"]["keys"].reverse()
            saved.write_text(json.dumps(report))
            self.assertEqual(cli(*args), 1)

    def test_lean_partial_map_and_ordered_reduction(self):
        kernel.lake(kernel.ROOT, "build", "ORProof.Finite").check_returncode()
        names = ["ORProof.Finite."+n for n in ("readSlot", "missingSlot", "orderedReduce", "quantified", "arithmetic")]
        source = """import ORProof.Finite
open ORProof.Finite
theorem skipped : short false (some false) none = some false := rfl
theorem reached : short false none (some false) = none := rfl
theorem empty : reduce (short true) (some false) .empty = some false := rfl
"""
        names += ["skipped", "reached", "empty"]
        source += "".join(f"run_cmd ORProof.audit `{n}\n" for n in names)
        status, audits, log = kernel.audited_module(kernel.ROOT, source, names)
        self.assertEqual(status, "accepted", log[:600])
        self.assertEqual(set(audits), set(names))
        wrong = source.replace("short false none (some false) = none", "short false none (some false) = some false")
        status, _, log = kernel.audited_module(kernel.ROOT, wrong, names)
        self.assertNotEqual(status, "accepted")
        self.assertIn("type mismatch", log)

    def test_differential_rejects_changed_values_predicates_costs_and_visits(self):
        for change in ("data", "layout", "cost", "guard", "visits", "origin", "direction"):
            result = expand(self.model, self.data)
            if change == "data":
                result["data"]["price"].reverse()
            elif change == "layout":
                result["layouts"]["chosen"]["keys"].reverse()
            elif change == "cost":
                result["problem"]["objective"] = 0
            elif change == "guard":
                result["problem"]["constraints"][0] = True
            elif change == "visits":
                result["goals"][0]["reached"] += 1
            elif change == "origin":
                next(iter(result["reads"].values()))["source"] = "/different"
            else:
                result["problem"]["direction"] = "minimize"
            with self.subTest(change=change), self.assertRaises(ValueError):
                review(self.model, self.data, result)
        result = expand(self.model, self.data)
        with self.assertRaisesRegex(ValueError, "budget"):
            review(self.model, self.data, result, work=1)

    def test_empty_map_mixed_scalar_and_quantified_decisions(self):
        self.model["sets"]["items"]["keys"] = []
        self.model["decisions"]["offset"] = dict(type="Int", domain=[-1, 1])
        self.model["objective"] = ["+", self.model["objective"], "offset"]
        data = dict(self.data, price=[], benefit=[])
        result = expand(self.model, data)
        summary = review(self.model, data, result)
        self.assertEqual((summary["decisions"], summary["feasible"], summary["reads"]), (3, 0, 0))
        self.assertEqual(result["layouts"]["chosen"]["keys"], [])
