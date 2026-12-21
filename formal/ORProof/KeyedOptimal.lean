import ORProof.Keyed

namespace ORProof.Keyed
open ORProof.Semantics (Point inside coverage box)

/-- None excludes every feasible decision. A witness records a normalized
    objective, not a rounded comparison against a reference value. -/
abbrev Answer := Option (Point × Int × Nat)

def atLeastAsGood (dir : String) (n : Int) (d : Nat) (cost : Number) : Prop :=
  if dir = "minimize" then n * (cost.den : Int) ≤ cost.num * (d : Int)
  else cost.num * (d : Int) ≤ n * (cost.den : Int)

instance (dir : String) (n : Int) (d : Nat) (cost : Number) :
    Decidable (atLeastAsGood dir n d cost) := by unfold atLeastAsGood; infer_instance

def Allowed (s : Model) (a : Answer) (cost : Number) : Prop :=
  match a with
  | none => False
  | some (_,n,d) => atLeastAsGood s.direction n d cost

instance (s : Model) (a : Answer) (c : Number) : Decidable (Allowed s a c) := by
  cases a <;> simp only [Allowed] <;> infer_instance

def Achieved (dense : Bool) (s : Model) (a : Answer) : Prop :=
  match a with
  | none => True
  | some (p,n,d) => inside (vars s) p ∧ ∃ flags cost,
      observe dense s p = some (flags,cost) ∧ flags.all (· == 1) = true ∧
      cost.num = n ∧ cost.den = d ∧ 0 < d

def Exact (dense : Bool) (s : Model) (a : Answer) : Prop :=
  (s.direction = "minimize" ∨ s.direction = "maximize") ∧ Achieved dense s a ∧
  ∀ p, inside (vars s) p → ∃ flags cost, observe dense s p = some (flags,cost) ∧
    0 < cost.den ∧ (flags.all (· == 1) = true → Allowed s a cost)

def hits (dense : Bool) (s : Model) (a : Answer) : Bool :=
  match a with
  | none => true
  | some (p,n,d) =>
    match observe dense s p with
    | none => false
    | some (flags,cost) => decide (p ∈ box (vars s)) && flags.all (· == 1) &&
        decide (cost.num = n ∧ cost.den = d ∧ 0 < d)

def checksPoint (dense : Bool) (s : Model) (a : Answer) (p : Point) : Bool :=
  match observe dense s p with
  | none => false
  | some (flags,cost) => decide (0 < cost.den ∧ (flags.all (· == 1) = true → Allowed s a cost))

theorem exactAnswer (dense : Bool) (s : Model) (a : Answer)
    (dir : s.direction = "minimize" ∨ s.direction = "maximize")
    (attain : hits dense s a = true)
    (all : (box (vars s)).all (checksPoint dense s a) = true) : Exact dense s a := by
  refine ⟨dir, ?_, ?_⟩
  · cases a with
    | none => trivial
    | some pair =>
      rcases pair with ⟨p,n,d⟩
      unfold hits at attain
      cases ho : observe dense s p with
      | none => simp [ho] at attain
      | some pair =>
        rcases pair with ⟨flags,cost⟩
        simp only [ho, Bool.and_eq_true, decide_eq_true_eq] at attain
        exact ⟨(coverage _ _).mp attain.1.1, flags, cost, ho, attain.1.2, attain.2⟩
  · intro p hp
    have step := List.all_eq_true.mp all p ((coverage _ _).mpr hp)
    unfold checksPoint at step
    split at step
    · contradiction
    · exact ⟨_, _, by assumption, of_decide_eq_true step⟩

end ORProof.Keyed
