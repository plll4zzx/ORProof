import ORProof.Optimization

open ORProof

-- A descending chain with a bottom. Each cost (some n) has a strictly
-- better successor (some (n+1)). No decision has cost none.
def chainLE : Option Nat → Option Nat → Prop
  | none, _ => True
  | some _, none => False
  | some a, some b => b ≤ a

def chainProblem : Optimization Bool Nat (Option Nat) where
  domain := fun _ => True
  feasible := fun enabled _ => enabled = true
  cost := fun _ n => some n
  noWorse := chainLE

theorem chainOrder :
    (∀ x, chainLE x x) ∧
    (∀ x y, chainLE x y → chainLE y x → x = y) ∧
    (∀ x y z, chainLE x y → chainLE y z → chainLE x z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    cases x <;> simp [chainLE]
  · intro x y
    cases x <;> cases y <;> simp [chainLE] <;> omega
  · intro x y z
    cases x <;> cases y <;> cases z <;> simp [chainLE] <;> omega

theorem chainInfimum :
    (∀ n, chainProblem.feasible true n → chainLE none (chainProblem.cost true n)) ∧
    (∀ b, (∀ n, chainProblem.feasible true n → chainLE b (chainProblem.cost true n)) →
      chainLE b none) := by
  constructor
  · exact fun _ _ => True.intro
  · intro b h
    cases b with
    | none => exact True.intro
    | some n =>
      have impossible : n + 1 ≤ n := h (n + 1) rfl
      exact (Nat.not_succ_le_self n) impossible

theorem chainFeasibleUnattained :
    (∃ n, chainProblem.feasible true n) ∧
    (∀ n, chainProblem.cost true n ≠ none) ∧
    ¬ chainProblem.HasOptimum true := by
  refine ⟨⟨0, rfl⟩, fun _ => by simp [chainProblem], ?_⟩
  rintro ⟨n, _, best⟩
  exact Nat.not_succ_le_self n (best (n + 1) rfl)

theorem chainInfeasible : ¬ ∃ n, chainProblem.feasible false n := by
  simp [chainProblem]

run_cmd ORProof.audit `chainOrder
run_cmd ORProof.audit `chainInfimum
run_cmd ORProof.audit `chainFeasibleUnattained
run_cmd ORProof.audit `chainInfeasible
