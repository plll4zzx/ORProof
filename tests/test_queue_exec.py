"""Cross-check independently generated queue events against real host executions."""
from unittest import TestCase

from formal import enclosure, kernel, queue_proof as queue
from formal.expected import literal
from tests.test_exact_comparison import cli, example


class QueueExecution(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.lake(kernel.ROOT, "build", "ORProof.QueueExec", "ORProof.Audit").check_returncode()

    def check_lean(self, code, names):
        code = ("import ORProof.Audit\nimport ORProof.QueueExec\n" + code +
                "".join(f"run_cmd ORProof.audit `{name}\n" for name in names))
        status, _, log = kernel.audited_module(kernel.ROOT, code, names)
        self.assertEqual(status, "accepted", log)

    def test_program_visible_time_without_a_limit(self):
        edits = [("q_bounded and q_closed", "0 < q_left"),
                 ("decreases q_rank", "decreases q_rank + q_left"),
                 ("q - 1", "q + q_left - 1"),
                 ("on q_first", "on q_first + q_left")]
        a, _, _, raw = example([1,2], [2,3], 2, search=edits)
        row = cli.observe(a)
        proc = a.revision.program.procedures[0]
        self.assertIsNone(queue.policy_shape(proc, queue.instruction_set(proc)))
        self.assertEqual(row["output"]["point"], {"x":[0,1]})
        lines, names, info, layout, _, ledger = queue.encode(a,row,decision=True)
        model, _, _ = enclosure.model_and_meter(ledger, layout, 1)
        length = len(row["trace"])
        self.assertEqual((length,info["left"],info["clock_remaining"]), (56,0,21))
        # Run the interpreter directly in the kernel, without using checkedRun
        # or the equivalence theorem to derive any of these three equalities.
        code = "\n".join(lines) + f"""
def model : Enclosure.Model := {model}
def submitted : String := {literal(raw)}
theorem translated : QueueSource.interpret submitted = some program := by rfl
theorem generated : Queue.Exec.fromText submitted model seed.box {length} = some (steps,target) := by rfl
theorem extra : Queue.Exec.fromText submitted model seed.box 999 = some (steps,target) := by rfl
theorem short : Queue.Exec.fromText submitted model seed.box {length-1} = none := by rfl
"""
        self.check_lean(code, names + ["translated","generated","extra","short"])

    def test_unavailable_fields_and_illegal_transitions(self):
        code = """open ORProof ORProof.Queue
def m : Enclosure.Model := ⟨.coord 0, .le (.coord 0) (.const 1), false⟩
def root := initial (m.annotate [(0,1)]) 0
def runOne (op : Op) := Exec.drive m [op,.pause] 2 2 root
theorem noFocus : runOne (.split (.lit 0) 1) = none := by rfl
theorem noAxis : runOne (.focus .first 1) = none := by rfl
theorem negative : runOne (.focus (.lit (-1)) 1) = none := by rfl
theorem badRank : runOne (.loop .bounded .bounded (.lit (-2)) 1 1) = none := by rfl
theorem noPruning : Exec.drive m [.focus (.lit 0) 1,.prune 2,.finish] 3 3 root = none := by rfl
theorem noPartial : Exec.execute [.pause] m [(0,1)] 3 = none := by rfl
theorem unfinished : Exec.drive m [.focus (.lit 0) 1,.pause] 2 1 root = none := by rfl
"""
        self.check_lean(code, ["noFocus","noAxis","negative","badRank","noPruning","noPartial","unfinished"])

    def test_bounded_budget_is_charged_before_read(self):
        text = """program v1
algorithm Stop() implements host
  frontier live
  if live_bounded and live_left == 1
    suspend live
  finish live
"""
        code = f"""open ORProof ORProof.Queue
def m : Enclosure.Model := ⟨.const 0, .le (.const 0) (.const 1), false⟩
def root := initial (m.annotate []) 0
def submitted : String := {literal(text)}
def bounded (ticks : Nat) := do
  let code ← QueueSource.read submitted
  Exec.drive m code ticks ticks root
theorem exact : bounded 3 = some ([(0,.start),(1,.test true),(2,.pause)],
    {{root with pc := 2, used := 3, stopped := some true}}) := by rfl
theorem tooEarly : bounded 2 = none := by rfl
theorem changedGuard : bounded 4 = none := by rfl
theorem decision : Exec.fromText submitted m [] 3 = none := by rfl
"""
        self.check_lean(code, ["exact","tooEarly","changedGuard","decision"])
