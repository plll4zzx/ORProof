-- Check the cost statement before introducing any library predicates.
def expected : Prop :=
  ∀ (m n : Nat) (finish : Nat → Nat) (inbound outbound : Nat → Int) (depart : Nat → Nat),
    let input : List Cell :=
      [[↑m],[↑n],List.ofFn (fun i : Fin n => ↑(finish i.val)),
       List.ofFn (fun i : Fin n => inbound i.val),List.ofFn (fun j : Fin m => outbound j.val),
       List.ofFn (fun j : Fin m => ↑(depart j.val))]
    let machine : Program := ⟨input,submitted.procs⟩
    ∃ r : Report, check machine r = true ∧
      n*(8 + m*6) + 12 ≤ r.events.length ∧ r.events.length ≤ n*(8 + m*11) + 13 ∧
      ∀ s : Report, check machine s = true → r = s
