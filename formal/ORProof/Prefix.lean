import ORProof.Core

namespace ORProof

def prefixProgram : Program :=
  ⟨.lt, .add .cursor (.lit 1), .add .acc .item, .acc⟩

def invariant (xs : List Nat) (s : State) : Prop :=
  s.i ≤ xs.length ∧ s.acc = (xs.take s.i).sum

def rank (xs : List Nat) (s : State) : Nat := xs.length - s.i

/-- Indexed by the submitted syntax and the independent contract. -/
def Certificate (p : Program) (c : Contract) : Prop :=
  ∀ xs, Obligations p c xs (invariant xs) (rank xs)

theorem Certificate.correct {p c} (h : Certificate p c) : Correct p c :=
  fun xs => (h xs).sound

theorem Certificate.safe {p c} (h : Certificate p c)
    {xs s} (r : Reach p xs s) :
    invariant xs s ∧ (p.guard.test s.i xs.length → s.i < xs.length) := by
  have inv := (h xs).reachable r
  refine ⟨inv, ?_⟩
  intro guard
  rcases (h xs).progress s inv with ret | ⟨t, _, _, dec⟩
  · simp [step, guard] at ret
    split at ret <;> contradiction
  · unfold rank at dec
    omega

private theorem sum_snoc (xs : List Nat) (x : Nat) :
    (xs ++ [x]).sum = xs.sum + x := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.add_assoc]

theorem certifiedPrefix : Certificate prefixProgram .sum := by
  intro xs
  constructor
  · simp [invariant, start]
  · simp [rank, start]
  intro s hs
  obtain ⟨bound, eq⟩ := hs
  by_cases lt : s.i < xs.length
  · right
    refine ⟨⟨s.i + 1, s.acc + xs[s.i]⟩, ?_, ?_, ?_⟩
    · simp [step, prefixProgram, Guard.test, lt, Expr.eval, List.getElem?_eq_getElem lt]
    · refine ⟨lt, ?_⟩
      change s.acc + xs[s.i] = (xs.take (s.i + 1)).sum
      rw [List.take_succ_eq_append_getElem lt, sum_snoc, eq]
    · simp only [rank]
      omega
  · left
    have last : s.i = xs.length := by omega
    simp [step, prefixProgram, Guard.test, Expr.eval, last, eq, Contract.expected]

theorem prefix_correct : Correct prefixProgram .sum := certifiedPrefix.correct

end ORProof
