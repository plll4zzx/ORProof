"""Check exact map semantics against independent evaluations, including failed rows."""
import json
from unittest import TestCase
from unittest.mock import patch

from checks.keyed import RATIONAL, verify
from core.math import Diagnostic, identity
from formal import kernel, keyed
from tests.test_keyed import inputs, receipt, REQUIRED


class RationalMaps(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.lake(kernel.ROOT, "build", "ORProof.KeyedVisits", "ORProof.KeyedTypes", "ORProof.Expected").check_returncode()

    def test_partial_map_and_exact_results_replay_only_with_matching_profile(self):
        pair = inputs("blend")
        r = receipt(*pair)
        with self.assertRaisesRegex(Diagnostic, "E_CAPABILITY"):
            verify(*pair, r, r["receipt"])
        report = verify(*pair, r, r["receipt"], rational=True)
        proof = report["proof"]
        self.assertEqual(report["schema"], RATIONAL)
        self.assertEqual(proof["scope"], "rational_instance")
        self.assertEqual(set(proof["axioms"]), {*REQUIRED, "exactResults", "host_exactResults"})
        self.assertEqual(report["comparison"]["feasible"], 3)
        self.assertEqual([(v["numerator"],v["denominator"]) for v in proof["outcomes"]],
                         [(-1,3), (0,1), (1,3), (4,3), (1,21), (16,21)])
        self.assertEqual(proof["outcomes"][2]["flags"], [True, False])
        self.assertEqual([v["hits"] for v in proof["visits"] if v["field"] == "fee"],
                         [[[1,2],[3,2]]])
        self.assertEqual(verify(*pair, r, r["receipt"], rational=True, saved=report, pin=report["id"]), report)
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            verify(*pair, r, r["receipt"], saved=report, pin=report["id"])
        proof["outcomes"][0]["numerator"] = 0
        del report["id"]
        report["id"] = identity(RATIONAL, report)
        with self.assertRaisesRegex(Diagnostic, "E_REPLAY"):
            verify(*pair, r, r["receipt"], rational=True, saved=report, pin=report["id"])

    def test_signed_products_empty_folds_mixed_arithmetic_and_distinct_close_values(self):
        spec, data = map(json.loads, inputs("blend"))
        spec["sets"]["empty"] = dict(keys=[], order="ascending")
        n = 2**60
        spec["constraints"] = [["<", {"rat":[n,n+1]}, 1],
                               ["==", ["sum_over","x","empty",["get","fee","x"]],0],
                               ["==", ["product_over","x","empty",["get","fee","x"]],1]]
        spec["objective"] = ["*", ["min", -1, ["-", 0, "target"]],
                             ["product_over","x","sources",["get","yield_rate","x"]]]
        pair = json.dumps(spec),json.dumps(data)
        r = receipt(*pair)
        report = verify(*pair, r, r["receipt"], rational=True)
        self.assertEqual(report["comparison"]["feasible"], 6)
        for row in report["proof"]["outcomes"]:
            self.assertEqual((row["numerator"],row["denominator"]), (-5,21))

    def test_map_decisions_sorted_in_box_order_despite_reversed_declarations(self):
        spec, data = map(json.loads, inputs("selection"))
        spec["decisions"] = {"z":dict(type="Int",domain=[-1,0]), **spec["decisions"]}
        spec["objective"] = ["+", "z", {"rat":[1,5]}]
        pair = json.dumps(spec),json.dumps(data)
        r = receipt(*pair)
        rows = verify(*pair, r, r["receipt"], rational=True)["proof"]["outcomes"]
        self.assertEqual(len(rows),16)
        self.assertEqual(rows[0]["point"],[0,0,0,-1])
        self.assertEqual(rows[0]["numerator"],-4)
        self.assertEqual(rows[-1]["point"],[1,1,1,0])

    def test_kernel_rejects_changed_fraction_flags_and_missing_infeasible_point(self):
        pair = inputs("blend")
        r = receipt(*pair)
        names = (*keyed.AUDITS, "exactResults")
        for edit in ("drop", "flag", "denominator", "zero", "parameter", "objective"):
            ir, values = keyed.reify(r, rational=True)
            rows = keyed.outcome_rows(r)
            source = pair
            if edit == "drop":
                rows.pop(0)
            elif edit == "flag":
                rows[0]["flags"][0] = True
            elif edit == "denominator":
                rows[0]["denominator"] = 4
            elif edit == "zero":
                source = pair[0], pair[1].replace("[1, -4]", "[1, 0]")
            elif edit == "parameter":
                values["fee"][1]["rat"] = [1, 4]  # Same truth value, different data.
            else:
                ir["objective"] = ["literal", "Rat", {"rat":[0,1]}, []]
            module = keyed.add_outcomes(keyed.generate(*source, ir, values, r["decisions"]), rows)
            status, _, log = kernel.audited_module(kernel.ROOT, module, names)
            with self.subTest(edit=edit):
                self.assertNotEqual(status, "accepted")
                self.assertIn("invalid rational" if edit == "zero" else "false", log)

    def test_erased_fraction_and_outcome_wire_budget(self):
        spec, data = map(json.loads, inputs("selection"))
        spec["sets"]["empty"] = dict(keys=[], order="ascending")
        spec["constraints"] = [["forall", "x", "empty", ["<", {"rat":[1,2]}, 1]]]
        with patch.object(kernel, "build", side_effect=AssertionError):
            pair = json.dumps(spec), json.dumps(data)
            r = receipt(*pair)
            with self.assertRaisesRegex(Diagnostic, "E_CAPABILITY"):
                verify(*pair, r, r["receipt"])
            spec["objective"] = ["product_over","x","items",{"rat":[1,10**1500]}]
            pair = json.dumps(spec), json.dumps(data)
            r = receipt(*pair)
            with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
                verify(*pair, r, r["receipt"], rational=True)

    def test_unavailable_or_nonintegral_indices_and_denominators(self):
        spec, data = map(json.loads, inputs("blend"))
        with patch.object(kernel, "build", side_effect=AssertionError):
            for objective in (["ceil_div", 2, "target"], ["get","fee",{"rat":[1,1]}]):
                with self.assertRaisesRegex(Diagnostic, "E_TYPE"):
                    receipt(json.dumps(dict(spec, objective=objective)), json.dumps(data))
            data["target"]["rat"][1] = 0
            with self.assertRaisesRegex(Diagnostic, "E_ZERO"):
                receipt(json.dumps(spec), json.dumps(data))
