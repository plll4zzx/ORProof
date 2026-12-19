import ORProof.Loop

namespace ORProof.Analysis
open Loop

variable {S A R : Type} {m : Machine S A R} {post : R → Prop}

/-- The entire action list, including a checked exit. No policy is fixed here. -/
def Trace (machine : Machine S A R) : S → List A → R → Prop
  | s, [], r => machine.safe s ∧ ¬machine.guard s ∧ r = machine.answer s
  | s, a :: tail, r => machine.safe s ∧ machine.guard s ∧ machine.allowed s a ∧
      Trace machine (machine.step s a) tail r

theorem realizes {s : S} {k : Nat} (h : Within m post k s) :
    ∃ xs r, Trace m s xs r := by
  induction k generalizing s with
  | zero => exact False.elim h
  | succ k ih =>
    by_cases hg : m.guard s
    · obtain ⟨⟨a, ha⟩, all⟩ := h.2.1 hg
      obtain ⟨xs, r, tail⟩ := ih (all a ha)
      exact ⟨a :: xs, r, h.1, hg, ha, tail⟩
    · exact ⟨[], m.answer s, h.1, hg, rfl⟩

theorem exitPost {s : S} {k : Nat} {xs : List A} {r : R}
    (h : Within m post k s) (tr : Trace m s xs r) : post r := by
  induction xs generalizing s k with
  | nil =>
    cases k with
    | zero => exact False.elim h
    | succ k => rw [tr.2.2]; exact h.2.2 tr.2.1
  | cons a tail ih =>
    cases k with
    | zero => exact False.elim h
    | succ k => exact ih ((h.2.1 tr.2.1).2 a tr.2.2.1) tr.2.2.2

variable {D Z : Type}

/-- The concrete domain and abstract feasible set are independently supplied. -/
def Covers (domain : D → Prop) (region : Z → Prop) (link : D → Z → Prop) :=
  ∀ d, domain d → ∃ z, region z ∧ link d z

def Dominates (domain : D → Prop) (region : Z → Prop) (link : D → Z → Prop)
    (violation : D → Int) (objective : Z → Int) :=
  ∀ d z, domain d → region z → link d z → violation d ≤ objective z

theorem transfer {domain : D → Prop} {region : Z → Prop} {link : D → Z → Prop}
    {violation : D → Int} {objective : Z → Int} {u : Int}
    (cover : Covers domain region link)
    (dom : Dominates domain region link violation objective)
    (bound : ∀ z, region z → objective z ≤ u) : ∀ d, domain d → violation d ≤ u := by
  intro d hd
  obtain ⟨z, feasible, related⟩ := cover d hd
  exact Int.le_trans (dom d z hd feasible related) (bound z feasible)

end ORProof.Analysis
