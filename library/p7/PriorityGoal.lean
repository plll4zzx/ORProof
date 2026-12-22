-- The demand and the shared capacity are unbounded. Both delivery lanes
-- are limited to seven units. The objective uses the original two prices.
def expected : Prop :=
  ∀ (a b capacity : Nat),
    let machine : Program := ⟨[[a],[b],[capacity]],submitted.procs⟩
    ∃ r : Report, check machine r = true ∧
      (∃ x y : Int, r.answer = [[x],[y]] ∧
        0 ≤ x ∧ x ≤ 7 ∧ x ≤ a ∧ 0 ≤ y ∧ y ≤ 7 ∧ y ≤ b ∧ x+y ≤ capacity ∧
        (∀ u v : Int, 0 ≤ u → u ≤ 7 → u ≤ a → 0 ≤ v → v ≤ 7 → v ≤ b → u+v ≤ capacity →
          2*u+v ≤ 2*x+y)) ∧
      r.events.length = 1 ∧
      ∀ s : Report, check machine s = true → r = s
