-- Host statement for an arbitrary decoded program with the declared input and
-- decision order. Elaborate before loading any algorithm-specific proof code.
def expected : Prop :=
  ∀ (weight : Nat → Nat) (profit : Nat → Int) (size budget : Nat),
    let input : List Cell :=
      [[(budget : Int)],[(size : Int)],List.ofFn (fun j : Fin size => profit j),
       List.ofFn (fun j : Fin size => (weight j : Int))]
    let machine : Program := ⟨input,submitted.procs⟩
    ∃ r : Report, check machine r = true ∧
      (∃ x : Nat → Nat, ∃ xs : List Int,
        r.answer = [xs] ∧ xs.length = size ∧ (∀ j, j < size → xs[j]? = some (x j : Int)) ∧
        Knapsack.feasible weight size budget x ∧
        (∀ y, Knapsack.feasible weight size budget y →
          Knapsack.value profit size y ≤ Knapsack.value profit size x) ∧
        size * (5*(budget+1)+4) + 4*size + 10 ≤ r.events.length ∧
        r.events.length ≤ size * (8*(budget+1)+4) + 5*size + 10) ∧
      ∀ s : Report, check machine s = true → r = s
