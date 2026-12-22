"""Stable preference and data-dependent menu charges on the typed machine."""
import re
from unittest import TestCase

from formal import family_graph, kernel
from tests.test_p7_cover_stack import PROFILE, PIN, machine
from tests.test_stack_paths import recursive


PREFERENCE = "43090635fcf3bf35a38fa051d5e3b7f92a69ffeb875f76b7163b4ca6c0a7d8c4"

SOURCE = """program v1

algorithm Select() implements host
  state i = 0
  choose i in range(capacity + 1) where i < capacity and 0 < i prefer 0 - 5
  else
    return x = 0
  return x = i
"""

TYPED = """namespace ChoiceTest
open ORProof ORProof.StackMachine ORProof.AllActions ORProof.StackPaths ORProof.Segment

def code := submitted.procs[0]'(by decide)
def machine (n : Nat) : Program := ⟨[[↑n]],submitted.procs⟩
def head : Frame := {proc := 0,pc := 1,locals := [some [0]]}
def extent := Term.bin .add (.load (.input 0)) (.num 1)
def less := Term.bin .lt (.load (.slot 0)) (.load (.input 0))
def pos := Term.bin .lt (.num 0) (.load (.slot 0))
def test := Term.bin .both less pos
def rank := Term.bin .sub (.num 0) (.num 5)
def ready (n j : Nat) := decide (j < n ∧ 0 < j)
def cost (n j : Nat) : Bill := if j < n then ⟨3,2⟩ else ⟨2,1⟩

theorem priced (n : Nat) :
    Pricing (machine n) head 0 extent test rank (n+1) (ready n)
      (fun _ => -5) ⟨1,0⟩ (cost n) (fun _ => ⟨0,0⟩) := by
  constructor
  · decide
  · intro w
    rw [Int.natCast_add,Int.natCast_one]
    exact ⟨_,rfl,rfl,rfl⟩
  · intro j _
    have left : Measured (value (machine n) (trial head 0 j) less)
        (bit (decide ((j : Int) < (n : Int)))) ⟨2,1⟩ := fun _ => ⟨_,rfl,rfl,rfl⟩
    have right : Measured (value (machine n) (trial head 0 j) pos)
        (bit (decide (0 < (j : Int)))) ⟨1,1⟩ := fun _ => ⟨_,rfl,rfl,rfl⟩
    have bill := measuredAnd left (fun _ => right)
    unfold test
    refine ⟨bit (ready n j),?_,by cases ready n j <;> decide⟩
    by_cases le : j < n <;> by_cases gt : 0 < j <;>
      simpa [bit,binary,cost,ready,le,gt] using bill
  · exact fun _ _ _ _ => ⟨_,rfl,rfl,rfl⟩

theorem actual (n : Nat) (large : 1 < n) (s : State) (rest : List Frame)
    (stack : s.stack = head :: rest) (valid : Valid (machine n) s) :
    ∃ event t, view (machine n) false s = some (.inr [(⟨event,
      some ⟨(List.range (n+1)).filter (ready n),some 1,some 1,false⟩⟩,t)]) ∧
      t.stack = picked head 3 0 1 :: rest ∧ Valid (machine n) t := by
  obtain ⟨i,e,t,win,path,next,vt⟩ := fixedChoice (proc := code)
    (bl := code.blocks[1]'(by decide)) (fallback := true)
    ⟨rfl,rfl⟩ rfl stack valid (priced n) ⟨1,by omega,by simp [ready,large]⟩
  have eq : i = 1 := by
    apply LocalRange.unique win
    refine ⟨by omega,by simp [ready,large],?_⟩
    intro j _ ok
    simp [ready] at ok
    exact .inr ⟨rfl,ok.2⟩
  subst i
  exact ⟨e,t,path,next,vt⟩

theorem chargedAll (s : State) (rest : List Frame)
    (stack : s.stack = head :: rest) (valid : Valid (machine 4) s) :
    ∃ e, ∃ next : Nat → State,
      view (machine 4) true s = some (.inr ([1,2,3].map fun a =>
        (⟨e,some ⟨[1,2,3],some 1,some a,false⟩⟩,next a))) ∧
      ∀ a ∈ [1,2,3], (next a).stack = picked head 3 0 a :: rest ∧
        (next a).account.total.reads = s.account.total.reads + 15 ∧
        (next a).account.total.comparisons = s.account.total.comparisons + 11 := by
  obtain ⟨i,e,next,win,path,facts⟩ := liveView (proc := code)
    (bl := code.blocks[1]'(by decide)) (fallback := true)
    ⟨rfl,rfl⟩ rfl stack valid (priced 4) ⟨1,by decide,by decide⟩
  have eq : i = 1 := by
    apply LocalRange.unique win
    refine ⟨by decide,by decide,?_⟩
    intro j _ ok
    simp [ready] at ok
    exact .inr ⟨rfl,ok.2⟩
  subst i
  refine ⟨e,next,path true,?_⟩
  intro a ha
  simp at ha
  obtain ⟨st,_,rd,cmp⟩ := facts a (by omega) (by simp [ready]; omega)
  exact ⟨st,rd,cmp⟩

theorem chargedFallback (s : State) (rest : List Frame)
    (stack : s.stack = head :: rest) (valid : Valid (machine 1) s) :
    ∃ e t, (∀ all, view (machine 1) all s = some (.inr [(⟨e,some ⟨[],none,none,true⟩⟩,t)])) ∧
      t.stack = {head with pc := 2} :: rest ∧
      t.account.total.reads = s.account.total.reads + 6 ∧
      t.account.total.comparisons = s.account.total.comparisons + 3 := by
  obtain ⟨_,fallback⟩ := emptyView (proc := code) (bl := code.blocks[1]'(by decide))
    (fallback := true) ⟨rfl,rfl⟩ rfl stack valid (priced 1)
    (by intro i _; simp [ready])
  obtain ⟨e,t,path,st,_,rd,cmp⟩ := fallback rfl
  exact ⟨e,t,path,st,rd,cmp⟩

end ChoiceTest
run_cmd ORProof.audit `ChoiceTest.priced
run_cmd ORProof.audit `ChoiceTest.actual
run_cmd ORProof.audit `ChoiceTest.chargedAll
run_cmd ORProof.audit `ChoiceTest.chargedFallback
"""

INDEXED = """namespace PriceTest
open ORProof ORProof.StackMachine ORProof.AllActions ORProof.StackPaths
def p : Program := ⟨[[3,-5,-5]],[]⟩
def f : Frame := {proc := 0, pc := 0, locals := [some [8]]}
def i : Term := .load (.slot 0)
def test : Term := .bin .both (.bin .lt i (.num 3)) (.bin .lt (.num 0) i)
def score : Term := .index (.input 0) i
def allowed (j : Nat) := decide (0 < j ∧ j < 3)
def checks (j : Nat) : Bill := if j < 3 then ⟨2,2⟩ else ⟨1,1⟩
def ranks (_ : Nat) : Bill := ⟨2,0⟩
def price (_ : Nat) : Int := -5

theorem rules : Pricing p f 0 (.num 4) test score 4 allowed price ⟨0,0⟩ checks ranks := by
  constructor
  · decide
  · exact fun w => ⟨w,rfl,rfl,rfl⟩
  · intro j hj
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact ⟨0,fun w => ⟨_,rfl,rfl,rfl⟩,by decide⟩
    · exact ⟨1,fun w => ⟨_,rfl,rfl,rfl⟩,by decide⟩
    · exact ⟨1,fun w => ⟨_,rfl,rfl,rfl⟩,by decide⟩
    · exact ⟨0,fun w => ⟨_,rfl,rfl,rfl⟩,by decide⟩
  · intro j _ ok
    simp only [allowed,decide_eq_true_eq] at ok
    have h : j = 1 ∨ j = 2 := by omega
    rcases h with rfl|rfl <;> exact fun w => ⟨_,rfl,rfl,rfl⟩

theorem result (w : Work) :
    ∃ m u, menu p f 0 (.num 4) test score w = some (m,u) ∧
      m.choices.reverse = [1,2] ∧ m.best = some (1,-5) ∧
      u.counts.reads = w.counts.reads + 11 ∧
      u.counts.comparisons = w.counts.comparisons + 8 := by
  obtain ⟨m,u,e,order,_,win,rd,cmp⟩ := preferredMenu rules w
  change m.choices.reverse = [1,2] at order
  have len := congrArg List.length order
  simp at len
  refine ⟨m,u,e,order,(win 1 (-5)).mpr ⟨rfl,by decide,by decide,?_⟩,rd,?_⟩
  · intro j _ hj
    simp only [allowed,decide_eq_true_eq] at hj
    exact .inr ⟨rfl,hj.1⟩
  · rw [len] at cmp
    change u.counts.comparisons = w.counts.comparisons + 0 + 7 + (2 - 1) at cmp
    omega

def observe (t : Term) (n : Int) :=
  (menu p f 0 (.num n) t score (ORProof.Segment.startWork f [])).map fun out =>
    (out.1.choices.reverse,out.1.best,out.2.counts.reads,out.2.counts.comparisons)

theorem replay : observe test 4 = some ([1,2],some (1,-5),11,8) := by decide +kernel
theorem empty : observe test 0 = some ([],none,0,0) := by decide +kernel
theorem blocked : observe (.num 0) 4 = some ([],none,0,0) := by decide +kernel
theorem badIndex : observe (.num 1) 4 = none := by decide +kernel
end PriceTest
run_cmd ORProof.audit `PriceTest.rules
run_cmd ORProof.audit `PriceTest.result
run_cmd ORProof.audit `PriceTest.replay
run_cmd ORProof.audit `PriceTest.empty
run_cmd ORProof.audit `PriceTest.blocked
run_cmd ORProof.audit `PriceTest.badIndex
"""


class Preference(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        profile, _, fragments = family_graph.package(PROFILE, PIN)
        modules = (*family_graph.MODULES, *profile["modules"], "ORProof.LocalRange")
        kernel.lake(kernel.ROOT, "build", *modules).check_returncode()
        end = next(i for i, ref in enumerate(profile["proof"]) if ref["file"] == "StackMenu.lean")
        rule = (family_graph.LIB / "StackPreference.lean").read_text(encoding="utf8")
        if kernel.digest(rule) != PREFERENCE:
            raise AssertionError("unreviewed preference lemma")
        header = "\n".join("import "+m for m in modules)
        cls.shared = "\n".join([header, *fragments[:end+1], rule.removeprefix("import ORProof.LocalRange\n")])

    def audit(self, extra, rejected=()):
        src = self.shared + extra
        names = re.findall(r"^run_cmd ORProof.audit `([.\w]+)", src, re.M)
        status, axioms, log = kernel.audited_module(kernel.ROOT, src, names)
        self.assertEqual(set(axioms), set(names), log[-1200:])
        self.assertEqual({k for k, v in axioms.items() if "sorryAx" in v}, set(rejected), log[-1200:])
        if rejected:
            self.assertNotEqual(status, "accepted")
            self.assertIn("ORPROOF_FORBIDDEN", log)
        else:
            self.assertEqual(status, "accepted", log[-1200:])
            self.assertIn("ORProof.AllActions.fixedChoice", axioms)

    def test_fixed_edge_of_submitted_program_and_indexed_charge(self):
        enc, data, _, _ = recursive(SOURCE, 4)
        self.audit(machine(enc, data) + TYPED + INDEXED)

    def test_later_tie_and_billing_a_skipped_operand_are_rejected(self):
        self.audit(INDEXED + """
namespace PriceTest
theorem lastTie : observe test 4 = some ([1,2],some (2,-5),11,8) := by decide +kernel
theorem eager : observe test 4 = some ([1,2],some (1,-5),12,9) := by decide +kernel
end PriceTest
run_cmd ORProof.audit `PriceTest.lastTie
run_cmd ORProof.audit `PriceTest.eager
""", ("PriceTest.lastTie", "PriceTest.eager"))

    def test_host_menu_order_price_and_fallback(self):
        for score in ("0 - 5", "0 - i"):
            for n in range(13):
                with self.subTest(score=score, capacity=n):
                    _, _, paths, selected = recursive(SOURCE.replace("0 - 5", score), n)
                    legal = list(range(1, n))
                    self.assertEqual([p["actions"] for p in paths], [[i] for i in legal] or [[]])
                    win = min(legal, key=lambda i: -5 if score == "0 - 5" else -i, default=None)
                    self.assertEqual(selected["actions"], [] if win is None else [win])
                    self.assertEqual(selected["output"]["point"]["x"], win or 0)
                    # One extent read, two per first comparison, a third on the
                    # short-circuit continuation, optional score and return reads.
                    reads = 1 + 2*(n+1) + n + (len(legal) if score == "0 - i" else 0) + bool(legal)
                    compares = n+1 + n + max(0, len(legal)-1)
                    for path in paths:
                        self.assertEqual(path["counts"]["reads"], reads)
                        self.assertEqual(path["counts"]["comparisons"], compares)
                        self.assertEqual(path["counts"]["writes"], 1 + bool(legal))
