import ORProof.StackDecode
import ORProof.Semantics

namespace ORProof.ExecutionBridge
open StackMachine Semantics

/-- An affine objective on a nonempty integer interval is minimized at an endpoint. -/
theorem endpoint (lo hi w x : Int)
    (ends : w*x ≤ w*lo ∧ w*x ≤ w*hi) :
    ∀ y : Int, lo ≤ y → y ≤ hi → w*x ≤ w*y := by
  intro y left right
  by_cases sign : 0 ≤ w
  · exact Int.le_trans ends.1 (Int.mul_le_mul_of_nonneg_left left sign)
  · exact Int.le_trans ends.2 (Int.mul_le_mul_of_nonpos_left (by omega) right)

structure Visit where
  lo : Int
  hi : Int
  weight : Int
  answer : Int

def Visit.good (v : Visit) : Bool :=
  decide (v.lo ≤ v.answer ∧ v.answer ≤ v.hi ∧
    v.weight*v.answer ≤ v.weight*v.lo ∧ v.weight*v.answer ≤ v.weight*v.hi)

/-- Read the actual argument frame at each solver return. No separate host log. -/
def visits (p : Program) (solver : Nat) : State → List Event → Option (List Visit)
  | _, [] => some []
  | s, e::es => do
    let (actual,t) ← step p s
    guard (actual = e)
    let rows ← visits p solver t es
    if e.proc == solver then
      if let some x := e.result then
        let f::_ := s.stack | none
        let [some [lo],some [hi],some [w]] := f.locals | none
        return ⟨lo,hi,w,x⟩ :: rows
    return rows

def observed (p : Program) (solver : Nat) (r : Report) :=
  (start p).bind fun s => visits p solver s r.events

def complete (p : Program) (solver : Nat) (r : Report) : Bool :=
  match observed p solver r with
  | none => false
  | some rows => r.account.calls[solver]? == some rows.length && rows.all Visit.good

def Solves (p : Program) (solver : Nat) (r : Report) : Prop :=
  Certified p r ∧ ∃ rows, observed p solver r = some rows ∧
    r.account.calls[solver]? = some rows.length ∧
    ∀ v ∈ rows, v.lo ≤ v.answer ∧ v.answer ≤ v.hi ∧
      ∀ y : Int, v.lo ≤ y → y ≤ v.hi → v.weight*v.answer ≤ v.weight*y

theorem solves {p : Program} {solver : Nat} {r : Report}
    (run : Certified p r) (h : complete p solver r = true) : Solves p solver r := by
  unfold complete at h
  cases found : observed p solver r with
  | none => simp [found] at h
  | some rows =>
    simp only [found, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    refine ⟨run,rows,found,h.1,?_⟩
    intro v hv
    have ok := of_decide_eq_true (show decide _ = true from h.2 v hv)
    exact ⟨ok.1,ok.2.1,endpoint _ _ _ _ ok.2.2⟩

/-- Both machines must terminate. Only answer cells are compared across machines. -/
def Agree (p q : Program) (answer : List Cell) :=
  (∃ a, Certified p a) ∧ (∃ b, Certified q b) ∧
    ∀ a b, Certified p a → Certified q b → a.answer = answer ∧ b.answer = answer

theorem compare {p q : Program} {a b : Report} {answer : List Cell}
    (left : Certified p a) (right : Certified q b)
    (x : a.answer = answer) (y : b.answer = answer) : Agree p q answer := by
  refine ⟨⟨a,left⟩,⟨b,right⟩,?_⟩
  intro u v hu hv
  rw [unique hu left, unique hv right]
  exact ⟨x,y⟩

end ORProof.ExecutionBridge
