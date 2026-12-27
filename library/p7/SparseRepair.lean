/- Locate an indispensable change in a sparse inequality. Column zero is
   the constant. The count measures inspected terms, not lookup or bit cost. -/
namespace ORProof.SparseRepair
open ORProof.SparseDual

def locate (x y : Point) : Row → Nat × Option (Nat × Int)
  | [] => (0, none)
  | (j,a)::rest =>
    if a * y j < a * x j then (1, some (j,a))
    else
      let v := locate x y rest
      (v.1 + 1, v.2)

theorem inspections (x y : Point) (r : Row) :
    (locate x y r).1 ≤ r.length := by
  induction r with
  | nil => simp [locate]
  | cons h r ih =>
    obtain ⟨j,a⟩ := h
    simp only [locate,List.length_cons]
    split <;> simp only <;> omega

def Progress (x y : Point) (r : Row) : Prop :=
  ∃ j a, (locate x y r).2 = some (j,a) ∧ (j,a) ∈ r ∧ j ≠ 0 ∧
    x j ≠ y j ∧ a * y j < a * x j

theorem decrease {x y : Point} (same : x 0 = y 0) (r : Row)
    (h : dot y r < dot x r) : Progress x y r := by
  unfold Progress
  induction r with
  | nil => simp [dot] at h
  | cons t r ih =>
    obtain ⟨j,a⟩ := t
    rw [locate]
    split
    · next drop =>
        refine ⟨j,a,rfl,List.mem_cons_self,?_,?_,drop⟩
        · intro eq
          subst j
          rw [same] at drop
          exact (Int.lt_irrefl _ drop)
        · intro eq
          rw [eq] at drop
          exact (Int.lt_irrefl _ drop)
    · simp only [dot] at h
      obtain ⟨k,b,hit,mem,pos,changed,drop⟩ := ih (by omega)
      exact ⟨k,b,hit,List.mem_cons_of_mem _ mem,pos,changed,drop⟩

theorem repair {x y : Point} {r : Row} (same : x 0 = y 0)
    (bad : 0 < dot x r) (fixed : dot y r ≤ 0) :
    Progress x y r ∧ (locate x y r).1 ≤ r.length :=
  ⟨decrease same r (by omega), inspections x y r⟩

end ORProof.SparseRepair
