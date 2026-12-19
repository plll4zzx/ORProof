import Std

/- A nondeterministic loop. Progress rules out empty-action deadlock.
   Universal successors cover all allowed actions, independently of preferences. -/
namespace ORProof.Loop

structure Machine (S A R : Type) where
  safe : S → Prop
  guard : S → Prop
  allowed : S → A → Prop
  step : S → A → S
  answer : S → R

variable {S A R : Type} (m : Machine S A R) (post : R → Prop)

/-- Fuel counts visits to the loop head, including the final exit. -/
def Within : Nat → S → Prop
  | 0, _ => False
  | k+1, s =>
    m.safe s ∧
    (m.guard s → (∃ a, m.allowed s a) ∧
      ∀ a, m.allowed s a → Within k (m.step s a)) ∧
    (¬m.guard s → post (m.answer s))

structure Obligations (inv : S → Prop) (rank : S → Nat) : Prop where
  safe : ∀ s, inv s → m.safe s
  progress : ∀ s, inv s → m.guard s → ∃ a, m.allowed s a
  preserve : ∀ s a, inv s → m.guard s → m.allowed s a → inv (m.step s a)
  decrease : ∀ s a, inv s → m.guard s → m.allowed s a → rank (m.step s a) < rank s
  exit : ∀ s, inv s → ¬m.guard s → post (m.answer s)

theorem sound {inv : S → Prop} {rank : S → Nat}
    (h : Obligations m post inv rank) (s : S) (init : inv s) :
    Within m post (rank s + 1) s := by
  suffices ∀ k t, inv t → rank t < k → Within m post k t from
    this _ _ init (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro t _ lt; exact False.elim (Nat.not_lt_zero _ lt)
  | succ k ih =>
    intro t ht lt
    refine ⟨h.safe t ht, ?_, h.exit t ht⟩
    intro guard
    refine ⟨h.progress t ht guard, ?_⟩
    intro a ha
    exact ih _ (h.preserve t a ht guard ha)
      (Nat.lt_of_lt_of_le (h.decrease t a ht guard ha) (Nat.le_of_lt_succ lt))

end ORProof.Loop
