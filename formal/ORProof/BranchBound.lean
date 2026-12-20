import ORProof.SymbolicMap

/- Goal-directed integer branching. The verifier reconstructs both literal
   subproblems. A bound on just one part never discharges a parent goal. -/
namespace ORProof.BranchBound
open Semantics FixedMap SymbolicMap

def narrow (left : Bool) (k : Int) : Nat → List Variable → List Variable
  | _, [] => []
  | 0, v :: vs =>
    (if left then { v with hi := k } else { v with lo := k+1 }) :: vs
  | i+1, v :: vs => v :: narrow left k i vs

def child (t : Task) (i : Nat) (k : Int) (left : Bool) : Task :=
  { t with variables := narrow left k i t.variables }

def legal (t : Task) (i : Nat) (k : Int) : Bool :=
  match t.variables[i]? with
  | none => false
  | some v => decide (v.lo ≤ k ∧ k < v.hi)

theorem cover (vs : List Variable) (i : Nat) (k : Int) (x : Point)
    (h : inside vs x) :
    inside (narrow true k i vs) x ∨ inside (narrow false k i vs) x := by
  induction vs generalizing i x with
  | nil => cases x <;> simp_all [inside, narrow]
  | cons v vs ih =>
    cases x with
    | nil => simp [inside] at h
    | cons a xs =>
      cases i with
      | zero =>
        simp only [inside, narrow, Bool.false_eq_true, ↓reduceIte] at *
        by_cases le : a ≤ k
        · exact Or.inl ⟨h.1, le, h.2.2⟩
        · exact Or.inr ⟨by omega, h.2⟩
      | succ i =>
        rcases ih i xs h.2.2 with l | r
        · exact Or.inl ⟨h.1, h.2.1, l⟩
        · exact Or.inr ⟨h.1, h.2.1, r⟩

theorem join (t : Task) (i : Nat) (k a b c z : Int)
    (_legal : legal t i k = true)
    (previous : Transform.Bound (norm t) a)
    (lhs : Transform.Bound (norm (child t i k true)) b)
    (rhs : Transform.Bound (norm (child t i k false)) c)
    (formula : z = max a (min b c)) : Transform.Bound (norm t) z := by
  rintro x ⟨hx, ok⟩
  have old := previous x ⟨hx, ok⟩
  rw [formula]
  rcases cover t.variables i k x hx with l | r
  · have h : b ≤ (norm t).cost x := lhs x ⟨l, ok⟩
    omega
  · have h : c ≤ (norm t).cost x := rhs x ⟨r, ok⟩
    omega

/-- Minimal sufficient threshold for transfer through this particular price
    map. This does not assert necessity for other proof strategies. -/
theorem threshold (p : Plan) (goal z : Int) (pos : 0 < p.scale)
    (prev : convert p (z-1) < goal) (hit : goal ≤ convert p z) :
    ∀ v, goal ≤ convert p v ↔ z ≤ v := by
  intro v
  constructor
  · intro good
    apply Int.le_of_not_gt
    intro lt
    exact (Int.not_le.mpr prev) (Int.le_trans good (monotone p pos v (z-1) (by omega)))
  · exact fun h => Int.le_trans hit (monotone p pos z v h)

theorem meet (p : Plan) (t : Task) (goal need actual : Int)
    (link : ∀ v, oriented t.direction goal ≤ convert p v ↔ need ≤ v)
    (enough : need ≤ actual)
    (lb : Transform.Bound (norm t) (convert p actual)) :
    IsBound t goal := by
  apply rawBound
  exact fun x hx => Int.le_trans ((link actual).mpr enough) (lb x hx)

end ORProof.BranchBound
