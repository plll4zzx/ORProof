"""Sparse decision-dependent keys, including absent reads under short circuits."""
from copy import deepcopy
from itertools import product
from pathlib import Path
from unittest import TestCase

from checks.finite_semantics import review
from core.finite import expand
from core.math import Diagnostic, load
from core.problem import declare
from formal import kernel

EX = Path(__file__).resolve().parents[1]/"examples/finite"


def lookup(keys, pairs, target="choice", order="ascending"):
    read = ["get", "rate", target]
    model = dict(schema="orproof.finite.v2", sets=dict(ids=dict(keys=keys, order=order)),
                 params=dict(rate=["Map", "ids", "Nat"]),
                 decisions=dict(choice=dict(type="Nat", domain=[0, 4])),
                 assumptions=[], constraints=[["and", ["has", "rate", target], ["<", read, 3]]],
                 objective="choice", direction="minimize")
    return model, dict(rate=pairs)


class DynamicKeys(TestCase):
    def test_empty_numeric_folds_are_computed_keys_even_if_never_read(self):
        for op, key in (("sum_over",0), ("product_over",1)):
            target = [op,"i","empty",["get","rate","i"]]
            for pairs in ([[0,1],[1,2]], []):
                s, d = lookup([0,1], pairs, target)
                s["sets"]["empty"] = dict(keys=[], order="ascending")
                r = expand(s,d)
                self.assertEqual(review(s,d,r)["feasible"], 5 if pairs else 0)
                row, = r["reads"].values()
                self.assertIsNone(row["key"])
                self.assertEqual(row.pop("observed"), [[key,5]] if pairs else [])
                row["key"] = key
                with self.assertRaisesRegex(ValueError, "source key"):
                    review(s,d,r)

    def test_source_key_cannot_be_relabelled_when_a_guard_skips_the_read(self):
        for key in (0, "choice"):
            s,d = lookup([0], [], key)
            r = expand(s,d)
            row, = r["reads"].values()
            if key == 0:
                row.update(key=None, observed=[])
            else:
                row.pop("observed")
                row.update(key=0)
            with self.assertRaisesRegex(ValueError, "source key"):
                review(s,d,r)

    def test_all_subsets_orders_and_huge_keys(self):
        keys = [0, 1, 3, 10**80]
        for flags in product((0, 1), repeat=4):
            prices = {k: j for j, k in enumerate(keys) if flags[j]}
            for order in ("ascending", "descending"):
                s, d = lookup(keys, [list(x) for x in prices.items()], order=order)
                r = expand(s, d)
                self.assertEqual(review(s, d, r)["decisions"], 5)
                model = declare(r["problem"]).bind(r["data"])
                for choice in range(5):
                    actual = model.evaluate(dict(choice=choice))
                    self.assertEqual(actual.feasible, prices.get(choice, 3) < 3)
                self.assertEqual(next(iter(r["reads"].values()))["observed"],
                                 [[k, 1] for k in prices if k <= 4])

    def test_assignment_covers_all_points_and_nested_origins(self):
        s, d = load(EX/"assignment.json"), load(EX/"assignment-data.json")
        r = expand(s, d)
        result = review(s, d, r)
        self.assertEqual((result["decisions"], result["feasible"], result["reads"]), (9, 2, 52))
        model = declare(r["problem"]).bind(r["data"])
        for a, b in product((1, 2, 3), repeat=2):
            point = model.evaluate(dict(assigned=[a, b]))
            self.assertEqual(point.feasible, {a, b} == {1, 3})
            self.assertEqual(point.objective, dict(d["cost"])[a]+dict(d["cost"])[b])
        for change in ("histogram", "dropped_copy", "origin"):
            edited = deepcopy(r)
            if change == "histogram":
                row = next(x for x in edited["reads"].values() if x["key"] is None)
                row["observed"][0][0] = 2
            elif change == "dropped_copy":
                path = next(k for k, x in edited["reads"].items() if x["map"] == "assigned")
                del edited["reads"][path]
                edited["goals"] = [g for g in edited["goals"] if g["path"] != path]
            else:
                next(iter(edited["reads"].values()))["source"] = "/other"
            with self.subTest(change=change), self.assertRaises(ValueError):
                review(s, d, edited)

    def test_missing_key_on_infeasible_point_and_in_assumption(self):
        s, d = lookup([0], [[0, 0]])
        s["constraints"].insert(0, False)
        s["objective"] = ["get", "rate", ["+", "choice", 0]]
        with self.assertRaises(Diagnostic) as error:
            expand(s, d)
        self.assertEqual((error.exception.code, error.exception.path, error.exception.actual["key"]),
                         ("E_KEY", "/objective/2", 1))
        s["params"]["wanted"] = "Nat"
        s["assumptions"] = [["<", ["get", "rate", "wanted"], 1]]
        with self.assertRaises(Diagnostic) as error:
            expand(s, dict(d, wanted=99))
        self.assertEqual((error.exception.code, error.exception.actual["key"]), ("E_KEY", 99))

    def test_empty_map_still_evaluates_key_and_guards(self):
        target = ["ceil_div", 1, "choice"]
        s, d = lookup([], [], target)
        with self.assertRaisesRegex(Diagnostic, "E_ZERO"):
            expand(s, d)
        s["constraints"][0] = ["or", ["==", "choice", 0], s["constraints"][0]]
        self.assertEqual(review(s, d, expand(s, d))["feasible"], 1)
        s, d = lookup([], [], ["get", "rate", "choice"])
        with self.assertRaisesRegex(Diagnostic, "E_KEY"):
            expand(s, d)

    def test_no_domain_or_version_coercion(self):
        for target in (True, -1, ["-", "choice", 0], {"rat": [1, 1]}):
            with self.assertRaises(Diagnostic):
                expand(*lookup([1], [[1, 2]], target))
        s, d = lookup([1], [[1, 2]])
        with self.assertRaises(Diagnostic):
            expand(dict(s, schema="orproof.finite.v1"), d)
        key = "choice"
        for _ in range(12):
            key = ["get", "rate", key]
        with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
            expand(*lookup([0, 1], [[0, 1], [1, 0]], key))

    def test_kernel_capped_minimum_and_missing(self):
        kernel.lake(kernel.ROOT, "build", "ORProof.Finite").check_returncode()
        names = ["ORProof.Finite."+k for k in ("scanSlot", "groupedSlot", "dynamicRead", "dynamicHas")]
        source = """import ORProof.Finite
open ORProof.Finite
theorem hit : scan 3 5 0 [100,5,0] = 1 := by decide
theorem miss : scan 3 7 0 [100,5,0] = 3 := by decide
"""
        names += ["hit", "miss"]
        source += "".join(f"run_cmd ORProof.audit `{n}\n" for n in names)
        status, audits, log = kernel.audited_module(kernel.ROOT, source, names)
        self.assertEqual(status, "accepted", log[:600])
        self.assertEqual(set(audits), set(names))
        wrong = source.replace("= 3 := by decide", "= 0 := by decide")
        status, _, log = kernel.audited_module(kernel.ROOT, wrong, names)
        self.assertNotEqual(status, "accepted")
        self.assertIn("false", log)
