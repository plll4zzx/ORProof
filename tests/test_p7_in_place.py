"""Frozen-core extension checks. Finite comparisons do not certify the source translation."""
from itertools import product
from pathlib import Path
from unittest import TestCase

from core.analysis import declare_analysis
from core.contracts import declare_contract
from core.math import load
from core.program import run
from formal import kernel
from frontends.task import compile_task

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "library/p7/InPlace.lean"
EXAMPLE = ROOT / "examples/p7/rolling"
NAMES = ["ORProof.InPlace."+k for k in (
    "cut", "complete", "rows_correct", "replenish_safe", "equal_values_wrong_mark", "marker_not_safe",
    "Selection.backward_safe", "Selection.solved", "Selection.recovery", "Selection.optimality",
    "Selection.forward_counterexample", "address", "disjoint", "buffer_cut", "buffer_correct",
    "Selection.skips", "Selection.predecessor", "Selection.packedOptimal",
    "Selection.restore_eq", "Selection.restoreOptimal",
    "Cells.commit_index", "Cells.commit_pair", "Cells.Represents.frame", "Cells.replaced",
    "Cells.step", "Cells.perform_update", "Cells.block", "Cells.offset", "Cells.indexed",
    "Cells.prepare_pair")]


class InPlace(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        kernel.lake(kernel.ROOT, "build", "ORProof.TableLoop", "ORProof.Knapsack",
                    "ORProof.StackMachine", "ORProof.Audit").check_returncode()
        cls.source = LIB.read_text(encoding="utf8")

    def test_overwrite_order_and_witness_audits(self):
        status, axioms, log = kernel.audited_module(kernel.ROOT, self.source, NAMES)
        self.assertEqual(status, "accepted", log[:800])
        self.assertTrue(kernel.valid_audit(NAMES, axioms))

    def test_reversing_proved_schedule_or_losing_mark_cannot_keep_theorem(self):
        for before, after, theorem in [
                ("descending (W+1)", "ascending (W+1)", "Selection.backward_safe"),
                ("+ v i, true)", "+ v i, false)", "Selection.solved"),
                ("decide (w i ≤ c", "decide (w i < c", "Selection.skips"),
                ("x = i * width + c then", "x = i * width + c + 1 then", "buffer_cut"),
                ("(put x i 1) else none", "(put x i 0) else none", "Selection.restore_eq"),
                ("a.counts.writes + 1", "a.counts.writes + 2", "Cells.commit_index"),
                ("some (i*width+c), tag p.2", "some c, tag p.2", "Cells.step"),
                ("pc := bl.next, locals := e", "pc := bl.alt, locals := e", "Cells.perform_update"),
                ("(.bin .mul row stride)", "(.bin .add row stride)", "Cells.offset")]:
            with self.subTest(change=before):
                self.assertIn(before, self.source)
                status, axioms, log = kernel.audited_module(kernel.ROOT, self.source.replace(before, after), NAMES)
                self.assertNotEqual(status, "accepted")
                self.assertIn("sorryAx", axioms.get("ORProof.InPlace."+theorem, []), log[:1000])

    def test_executable_against_binary_domain_and_stable_ties(self):
        manifest = load(EXAMPLE/"five-task.json")
        current = compile_task(ROOT, manifest)
        contract, analysis = [load(ROOT/manifest["imports"][role]["path"]) for role in ("contract", "analysis")]
        items = [(0, -1), (0, 2), (1, 0), (1, 2), (2, 3)]
        for n in range(4):
            for offered in product(items, repeat=n):
                weights = [w for w, _ in offered]
                profits = [v for _, v in offered]
                for capacity in range(4):
                    with self.subTest(offered=offered, capacity=capacity):
                        instance = current.instance.problem.bind(dict(n=n, w=weights, v=profits, capacity=capacity))
                        task = declare_analysis(declare_contract(instance.problem, contract, [instance]), analysis)
                        execution = run(current.revision.program, task, instance)
                        self.assertEqual(execution["status"], "execution_checked")
                        # A strict improvement skips later indices on ties. Compare all binary vectors
                        # directly, without the recurrence or its witness table.
                        vectors = (x for x in product((0, 1), repeat=n)
                                   if sum(w*b for w, b in zip(weights, x)) <= capacity)
                        best = min(vectors, key=lambda x: (-sum(v*b for v, b in zip(profits, x)), x[::-1]))
                        self.assertEqual(execution["output"]["point"]["x"], list(best))

    def test_revision_can_hide_a_failure_on_the_original_input(self):
        for key, expected in [("five", "execution_checked"), ("pair", "counterexample")]:
            original = compile_task(ROOT, load(EXAMPLE/(key+"-task.json")))
            edit, = load(EXAMPLE/(key+"-forward.json"))
            revised = original.revise(edit)
            self.assertEqual(original.analysis.id, revised.analysis.id)
            self.assertNotEqual(original.revision.program.id, revised.revision.program.id)
            for program, status in [(original, "execution_checked"), (revised, expected)]:
                row = run(program.revision.program, program.analysis, program.instance)
                self.assertEqual(row["status"], status)
