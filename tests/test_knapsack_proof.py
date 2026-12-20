"""Same finite contract, independent upper and lower reasoning for binary selection."""
from copy import deepcopy
from unittest import TestCase
from unittest.mock import patch

from core.analysis import declare_analysis
from core.contracts import declare_contract
from core.math import Diagnostic, load
from core.problem import declare
from formal.kernel import ROOT, check_module
from library.knapsack import NAMES, _render, compare, verify_table
from tests.test_box_search import EX, MODEL, PACK, TEXT, brute, program
from tests.test_cost import DP, TABLE


def task(instance):
    contract = declare_contract(instance.problem, load(EX / "contracts/decision.json"), [instance])
    return declare_analysis(contract, load(EX / "program/pack_analysis.json"))


def pack(w, v, capacity):
    return MODEL.bind(dict(n=len(w), w=w, v=v, capacity=capacity))


class KnapsackProof(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.host = task(PACK)
        cls.branch = program(PACK)
        cls.result = compare(TABLE, cls.branch, cls.host, PACK)

    def test_same_contract_with_no_point_enumeration(self):
        r = self.result
        self.assertEqual(r["status"], "optima_checked", r["table_proof"].get("log"))
        self.assertEqual(r["objective"], 15)
        self.assertEqual(r["table_exit"]["contract"], r["search_exit"]["contract"])
        self.assertEqual(r["table_exit"]["instance"], r["search_exit"]["instance"])
        self.assertEqual(r["search_exit"]["coverage"], "box_cover")
        self.assertEqual(r["table_exit"]["coverage"], "table_recurrence")
        self.assertEqual(r["certificate"]["table"]["exit"]["checked_points"], 0)
        self.assertEqual(set(NAMES), set(r["table_proof"]["axioms"]))
        self.assertNotIn("sorryAx", str(r["table_proof"]["axioms"]))
        self.assertEqual(r["trust"]["program_family"], "open")
        self.assertEqual(r["backtrack"], dict(source="execution", status="trace_checked",
                                             usage=[10, 8, 5, 5, 0, 0]))
        self.assertEqual(r["cost"]["updates"], 55)
        self.assertEqual(r["cost"]["input"]["bits"], 71)
        self.assertEqual(r["cost"]["table_cells"], 66)
        with patch("core.contracts.check.decision_domain", return_value=None):
            self.assertEqual(compare(TABLE, self.branch, self.host, PACK, r["certificate"]), r)

    def test_empty_zero_weight_negative_and_distinct_optimal_points(self):
        reverse = TEXT.replace("on q_first", "on q_first values(1, 0)")
        for instance in (pack([], [], 0), pack([0, 1, 0], [-1, 8, 3], 0), pack([1, 1], [1, 1], 1)):
            with self.subTest(instance=instance.id):
                r = compare(TABLE, program(instance, reverse), task(instance), instance)
                self.assertEqual(r["status"], "optima_checked", r["table_proof"].get("log"))
                self.assertEqual(r["objective"], brute(instance))
                self.assertEqual(r["backtrack"]["status"], "trace_checked")
                if dict(instance.parameters)["n"] == 2:
                    self.assertFalse(r["same_point"])
                    self.assertEqual(r["table_exit"]["point"]["x"], [1, 0])
                    self.assertEqual(r["search_exit"]["point"]["x"], [0, 1])

    def test_current_row_reuse_rejected_on_both_paths(self):
        instance = pack([2], [3], 4)
        broken = program(instance, DP.replace("previous - w[i]", "previous + stride - w[i]"))
        result = compare(broken, program(instance), task(instance), instance)
        self.assertEqual(result["status"], "incomplete")
        self.assertEqual(result["table_proof"]["cell"], dict(row=1, capacity=4, expected=3, actual=6))
        self.assertEqual(result["search_exit"]["objective"], 3)
        self.assertNotIn("table_exit", result)
        bad = [0]*5 + [0, 0, 3, 3, 6]
        self.assertEqual(verify_table(instance, bad, [1])["reason"], "recurrence")
        status, _, log = check_module(ROOT, _render(instance, bad, [1]), NAMES)
        self.assertNotEqual(status, "accepted")
        self.assertIn("ORPROOF_AXIOMS rowsOK sorryAx", log)

    def test_tie_recovery_is_checked_separately(self):
        instance = pack([1, 1], [1, 1], 1)
        rows = [0, 0, 0, 1, 0, 1]
        result = verify_table(instance, rows, [0, 1])
        self.assertNotEqual(result["status"], "kernel_table_checked")
        self.assertIn("ORPROOF_AXIOMS recoveryOK sorryAx", result["log"])
        self.assertEqual(verify_table(instance, rows, [1, 1])["reason"], "point_mismatch")
        with self.assertRaisesRegex(Diagnostic, "E_TABLE"):
            verify_table(instance, rows[:-1], [1, 0])

    def test_wrong_accumulator_with_correct_point_and_value(self):
        instance = pack([1], [3], 1)
        broken = program(instance, DP.replace("used = used + w[k]", "used = used"))
        result = compare(broken, program(instance), task(instance), instance)
        self.assertEqual(result["table_proof"]["objective"], 3)
        self.assertEqual(result["table_proof"]["point"]["x"], [1])
        self.assertEqual(result["backtrack"]["usage"], [0, 0])
        self.assertEqual(result["backtrack"]["status"], "open")
        self.assertNotIn("table_exit", result)
        self.assertIn("ORPROOF_AXIOMS backtrackOK sorryAx",result["table_proof"]["log"])
        self.assertEqual(result["status"], "incomplete")
        for bad in ([1], [1,False], [1,-1], ["1",0]):
            with self.subTest(bad=bad), self.assertRaisesRegex(Diagnostic, "/usage"):
                verify_table(instance, [0,0,0,3], [1], used=bad)

    def test_wrong_problem_trace_and_scope(self):
        spec = load(EX / "knapsack.json")
        spec["objective"] = ["+", spec["objective"], 1]
        shifted = declare(spec).bind(load(EX / "items.json"))
        with self.assertRaisesRegex(Diagnostic, "E_ENCODING"):
            verify_table(shifted, [], [])
        for key in ("search", "table"):
            saved = deepcopy(self.result["certificate"])
            saved[key]["trace"].pop()
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                compare(TABLE, self.branch, self.host, PACK, saved)
        for key in ("contract", "table", "search", "instance", "task", "sources"):
            saved = deepcopy(self.result["certificate"])
            saved["scope"][key] = "unrelated"
            with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                compare(TABLE, self.branch, self.host, PACK, saved)

    def test_unavailable_backend_preserves_box_proof(self):
        with patch("library.knapsack.build", side_effect=RuntimeError("backend down")):
            r = compare(TABLE, self.branch, self.host, PACK)
        self.assertEqual(r["status"], "incomplete")
        self.assertEqual(r["search_exit"]["objective"], 15)
        self.assertEqual(r["table_proof"]["status"], "unknown")
        self.assertNotIn("table_exit", r)
