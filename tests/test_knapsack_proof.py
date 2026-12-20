"""Same finite contract, independent upper and lower reasoning for binary selection."""
from copy import deepcopy
from dataclasses import replace
from unittest import TestCase
from unittest.mock import patch

from core.analysis import declare_analysis
from core.contracts import declare_contract
from core.math import Diagnostic, load
from core.problem import declare
from formal.kernel import ROOT, check_module
from library import table_program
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
        model = r["table_proof"]["loop_model"]
        self.assertEqual(model["scope"], "lean_definition")
        self.assertEqual(model["program_refinement"], "open")
        self.assertEqual((model["cells"], model["updates"], model["choices"], model["accumulators"]),
                         (66, 55, 5, 6))
        self.assertEqual((model["usage_source"], model["writes_source"]), ("supplied", "supplied"))
        self.assertTrue({model["optimality"], model["agreement"], model["order"]} <=
                        r["table_proof"]["axioms"].keys())
        self.assertEqual(r["backtrack"], dict(source="execution", status="trace_checked",
                                             usage=[10, 8, 5, 5, 0, 0]))
        self.assertEqual(r["cost"]["updates"], 55)
        self.assertEqual(r["cost"]["input"]["bits"], 71)
        self.assertEqual(r["cost"]["table_cells"], 66)
        with patch("core.contracts.check.decision_domain", return_value=None):
            self.assertEqual(compare(TABLE, self.branch, self.host, PACK, r["certificate"]), r)

    def test_structured_program_is_proved_separately_from_the_local_obligations(self):
        result = self.result
        receipt = result["structured_program"]
        self.assertEqual(receipt["status"], "proved", receipt.get("log"))
        self.assertEqual(receipt["scope"], "structured_semantics")
        self.assertEqual(receipt["blocks"], len(TABLE.procedures[0].blocks))
        self.assertEqual(receipt["program"], TABLE.id)
        self.assertEqual(receipt["extraction"], "trusted_python")
        self.assertEqual(receipt["runtime_refinement"], "open")
        self.assertEqual(result["trust"]["program_family"], "open")
        self.assertEqual(set(receipt["axioms"]), set(table_program.NAMES))
        self.assertNotIn("sorryAx", str(receipt["axioms"]))
        self.assertIn("theorem agreement", receipt["target_source"])
        renamed = program(PACK, DP.replace("TablePack", "Another").replace("previous", "base"))
        self.assertNotEqual(TABLE.id, renamed.id)
        self.assertEqual(table_program.structured(TABLE), table_program.structured(renamed))
        self.assertEqual(table_program.check_translation(renamed)["status"], "proved")
        with patch("library.table_program.lake", side_effect=RuntimeError("unavailable")):
            missing = table_program.check_translation(TABLE)
        self.assertEqual(missing["status"], "open")
        self.assertNotIn("theorem", missing)

    def test_structured_code_rejects_changed_control_data_and_specification(self):
        for old, new in (("previous - w[i]", "previous + stride - w[i]"),
                         ("used = used + w[k]", "used = used"),
                         ("chosen[k] = 1", "chosen[k] = 0"),
                         ("while c <= capacity", "while c < capacity"),
                         ("decreases n - i", "decreases n - 0"),
                         ("invariant used <= capacity", "invariant used <= capacity + 1"),
                         ("== table[n * stride + capacity]", "== table[n * stride + 0]")):
            with self.subTest(edit=old):
                changed = program(PACK, DP.replace(old,new))
                trial = table_program.check_translation(changed)
                self.assertEqual(trial["status"], "open")
                self.assertEqual(trial["reason"], "unproved")
                self.assertIn("rfl", trial["log"])
                self.assertNotIn("theorem", trial)

    def test_same_point_does_not_upgrade_the_program_theorem(self):
        instance = pack([1],[2],1)
        # Strict improvement is true in this instance. On ties, <= is incorrect.
        altered = program(instance, DP.replace("room] < table", "room] <= table"))
        r = compare(altered, program(instance), task(instance), instance)
        self.assertEqual(r["status"], "optima_checked")
        self.assertEqual(r["table_exit"]["point"]["x"], [1])
        self.assertEqual(r["structured_program"]["status"], "open")
        self.assertNotIn("theorem", r["structured_program"])
        self.assertEqual(r["trust"]["program_family"], "open")

    def test_replaying_a_full_report_rechecks_the_claimed_scope(self):
        tampered = deepcopy(self.result)
        tampered["structured_program"]["runtime_refinement"] = "proved"
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            compare(TABLE, self.branch, self.host, PACK, tampered)
        self.assertEqual(compare(TABLE, self.branch, self.host, PACK, self.result), self.result)

    def test_unstructured_edges_and_missing_blocks_fail_closed(self):
        p, = TABLE.procedures
        for i, delta in ((5,dict(alternate=6)), (7,dict(next=7)), (8,dict(next=10)),
                         (10,dict(alternate=-1)), (12,dict(next=5)), (18,dict(alternate=27)),
                         (22,dict(alternate=24)), (23,dict(next=-1)), (27,dict(next=0))):
            with self.subTest(pc=i):
                blocks = list(p.blocks)
                blocks[i] = replace(blocks[i], **delta)
                broken = replace(TABLE, procedures=(replace(p, blocks=tuple(blocks)),))
                with self.assertRaisesRegex(Diagnostic, "E_REFINEMENT"):
                    table_program.structured(broken)
        self.assertEqual(table_program.check_translation(self.branch)["reason"], "unsupported")

    def test_write_order_is_checked_even_for_equal_values(self):
        instance = pack([2], [3], 1)
        table = [0, 0, 0, 0]
        direct = verify_table(instance, table, [0])
        self.assertEqual(direct["status"], "kernel_table_checked")
        self.assertEqual(direct["loop_model"]["writes_source"], "derived")
        self.assertEqual(direct["loop_model"]["usage_source"], "derived")
        for records in ([[3, 0], [2, 0]], [[2, 0], [2, 0]], [[2, 1], [3, 0]]):
            with self.subTest(records=records):
                rejected = verify_table(instance, table, [0], writes=records)
                self.assertNotIn("loop_model", rejected)
                self.assertEqual(rejected["status"], "forbidden_axiom")
                self.assertIn("sorryAx", rejected["axioms"]["writesOK"])
                self.assertNotIn("sorryAx", rejected["axioms"]["loopAgreement"])
        for records in ([], [[2, 0]], [[2, 0], [3, False]], [[-1, 0], [3, 0]],
                        [[2, 0], [3, "0"]], [[2, 0], [3, 0], [4, 0]]):
            with self.subTest(records=records), self.assertRaisesRegex(Diagnostic, "/writes"):
                verify_table(instance, table, [0], writes=records)

    def test_loop_execution_and_locality_on_another_recurrence(self):
        source = """import ORProof.KnapsackLoop
import ORProof.Audit
open ORProof.TableLoop ORProof.Knapsack
def relax (i c : Nat) (prev : Memory Int) := min (prev c) (prev (c-1) - (i : Int))
theorem sameRow (width : Nat) : Local width relax := by
  intro i c hc u v agree
  unfold relax
  rw [agree c hc, agree (c-1) (by omega)]
theorem stages (width n : Nat) : Spec width n relax 0 (row width (fill width relax 0 n)) :=
  computed (sameRow width) n 0
theorem badRead : ¬ Local 2 (fun _ _ (prev : Memory Int) => prev 2) := by
  intro h
  have eq := h 0 0 (by decide) (fun _ => 0) (fun k => if k = 2 then 1 else 0)
    (by intro k hk; simp [show k ≠ 2 by omega])
  simp at eq
theorem concrete :
    let s := runTable (fun i => if i = 0 then 0 else 1) (fun _ => 3) 3 1
    s.used = 1 ∧ s.chosen 0 = 1 ∧ s.chosen 1 = 1 ∧ s.chosen 2 = 0 ∧
    s.history 3 = 0 ∧ s.history 2 = 0 ∧ s.history 1 = 1 ∧ s.history 0 = 1 := by decide
run_cmd ORProof.audit `stages
run_cmd ORProof.audit `badRead
run_cmd ORProof.audit `concrete
"""
        status, _, log = check_module(ROOT, source, ["stages", "badRead", "concrete"])
        self.assertEqual(status, "accepted", log[:800])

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
        self.assertNotIn("loop_model", result["table_proof"])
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
        for path in ("ORProof/TableLoop.lean", "ORProof/KnapsackLoop.lean", *table_program.SOURCES):
            saved = deepcopy(self.result["certificate"])
            self.assertIn(path, saved["scope"]["sources"])
            saved["scope"]["sources"][path] = "0"*64
            with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                compare(TABLE, self.branch, self.host, PACK, saved)

    def test_unavailable_backend_preserves_box_proof(self):
        with patch("library.knapsack.build", side_effect=RuntimeError("backend down")):
            r = compare(TABLE, self.branch, self.host, PACK)
        self.assertEqual(r["status"], "incomplete")
        self.assertEqual(r["search_exit"]["objective"], 15)
        self.assertEqual(r["table_proof"]["status"], "unknown")
        self.assertNotIn("table_exit", r)
