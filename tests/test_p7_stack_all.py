"""Check all-action semantics against actual program keys, including a nonpreferred path."""
import json
from unittest import TestCase

from core.math import load
from core.program import run
from core.wire import REPORT
from formal import family_graph, kernel
from formal.expected import literal
from formal.stack_paths import Encode
from frontends import task
from tests.p7.unweighted import ROOT
from tests.test_move_first import P, compile_program
from tests.test_p7_stack_induction import BASE, HASH, PROFILE
from tests.test_stack_paths import recursive

LIB = ROOT/"library/p7/StackAll.lean"
NAMES = ["ORProof.AllActions."+x for x in (
    "witness", "done", "fork", "singleton", "advance", "segment", "report", "ranked",
    "collected", "enumerated", "reflects", "complete", "counterexample")]


def concrete(enc, raw, good, preferred):
    keys = literal(REPORT.encode(enc.keys(), "/keys").decode())
    return LIB.read_text(encoding="utf8")+f"""
namespace ORProof.AllActions
open StackMachine StackPaths
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
def machine : Program := readStackMachine {keys} {literal(raw)}
theorem binding : machine = {enc.model()} := rfl
def initial : State := (start machine).get (by decide +kernel)
def accepts (ys : List Cell) : Bool := {good}
def onlyBest (ys : List Cell) : Bool := ys == {preferred}

theorem covers : Total machine initial (fun ys => accepts ys = true) := by
  apply complete.mpr
  exact ⟨64,by decide +kernel⟩

theorem selected : ((enumerate machine false 64 initial).map
    (fun paths => paths.all (fun r => onlyBest r.answer))) = some true := by decide +kernel

theorem missed : ∃ r, Walk machine true initial r ∧ onlyBest r.answer = false :=
  counterexample (depth := 64) (by decide +kernel)

theorem shallow : verify machine initial 2 accepts = none := by decide +kernel
end ORProof.AllActions

run_cmd ORProof.audit `ORProof.AllActions.binding
run_cmd ORProof.audit `ORProof.AllActions.covers
run_cmd ORProof.audit `ORProof.AllActions.selected
run_cmd ORProof.audit `ORProof.AllActions.missed
run_cmd ORProof.audit `ORProof.AllActions.shallow
"""


class StackAll(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        kernel.lake(kernel.ROOT, "build", "ORProof.StackRefinement", *family_graph.MODULES).check_returncode()

    def check_kernel(self, code, names):
        status, ax, log = kernel.audited_module(kernel.ROOT, code, names)
        self.assertEqual(status, "accepted", log[:3000])
        self.assertEqual(set(ax), set(names))
        self.assertTrue(all(set(v) <= kernel.APPROVED_AXIOMS for v in ax.values()))

    def test_ties_and_recursive_calls(self):
        program = compile_program((ROOT/"examples/program/greedy.orp").read_text(encoding="utf8"))
        jobs = dict(n=2,p=[1,1])
        greedy = Encode.from_program(program, P.bind(jobs))
        enc, raw, _, _ = recursive()
        names = NAMES+["ORProof.AllActions."+name for name in
                       ("binding","covers","selected","missed","shallow")]
        for case, data, good, preferred in [
            (greedy, json.dumps(jobs), "ys == [[0,1]] || ys == [[1,0]]", "[[0,1]]"),
            (enc, raw, "ys == [[2]] || ys == [[3]]", "[[3]]"),
        ]:
            with self.subTest(answer=preferred):
                self.check_kernel(concrete(case, data, good, preferred), names)

    def test_unbounded_report_implies_all_paths(self):
        bundle = family_graph.package(PROFILE, HASH)
        c = task.compile_task(ROOT, load(BASE/"scan-task.json"))
        code = family_graph.generate(bundle, c, run(c.revision.program,c.analysis,c.instance))
        headers, body = code.split("namespace ORProof.Auto", 1)
        # Keep the original proof package's simp set. StackRefinement registers
        # two additional automatic rewrites for the machine's counters.
        reset = "attribute [-simp] ORProof.StackRefinement.mc ORProof.StackRefinement.ce\n"
        code = headers+LIB.read_text(encoding="utf8")+reset+"namespace ORProof.Auto"+body+"""
namespace ORProof.Auto
open StackMachine FamilySource
theorem allPeriods (n : Nat) (rate : Nat → Int) :
    ∃ s, start (model n rate) = some s ∧ AllActions.Total (model n rate) s (fun ys =>
      ∃ x : Int, ys = [[x]] ∧ (0 ≤ x ∧ x ≤ 1) ∧
        ∀ y : Int, (0 ≤ y ∧ y ≤ 1) → x * sumI n rate ≤ y * sumI n rate) := by
  obtain ⟨r,ok,⟨x,ans,bounds,best⟩,_⟩ := sourceOptimal n rate
  refine ⟨_,rfl,?_⟩
  exact AllActions.report (r := r) rfl ok ⟨x,ans,bounds,best⟩
end ORProof.Auto
run_cmd ORProof.audit `ORProof.Auto.allPeriods
"""
        self.check_kernel(code, NAMES+bundle[0]["declarations"]+["ORProof.Auto.allPeriods"])
