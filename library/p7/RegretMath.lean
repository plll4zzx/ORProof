namespace ORProof.Regret
open FamilySource

/-- Worst opportunity loss on a prefix. The empty maximum is zero. -/
def worst (n : Nat) (a b : Nat → Int) : Int :=
  maxI n (fun j => a j - min (a j) (b j))

theorem extend (i : Nat) (a b : Nat → Int) :
    worst (i+1) a b = max (worst i a b) (a i - min (a i) (b i)) := by
  cases i with
  | zero =>
    change a 0 - min (a 0) (b 0) = max 0 (a 0 - min (a 0) (b 0))
    omega
  | succ => rfl

theorem delta (i : Nat) (a b : Nat → Int) :
    worst (i+1) a b = max (worst i a b) (a i - b i) := by
  have pos : 0 ≤ worst i a b := by
    cases i with
    | zero => exact Int.le_refl 0
    | succ j => rw [extend]; omega
  rw [extend]
  omega

def loss (n : Nat) (a b : Nat → Int) (x : Int) :=
  maxI n (fun j => (1 - x) * a j + x * b j - min (a j) (b j))

theorem levels (n : Nat) (a b : Nat → Int) :
    loss n a b 0 = worst n a b ∧ loss n a b 1 = worst n b a := by
  simp [loss,worst,Int.min_comm]

theorem least {n : Nat} {a b : Nat → Int} {x : Int}
    (choice : (x = 0 ∧ worst n a b ≤ worst n b a) ∨
              (x = 1 ∧ worst n b a ≤ worst n a b)) :
    (0 ≤ x ∧ x ≤ 1) ∧ ∀ y : Int, (0 ≤ y ∧ y ≤ 1) → loss n a b x ≤ loss n a b y := by
  obtain ⟨l,r⟩ := levels n a b
  refine ⟨by omega,?_⟩
  intro y bounds
  have casesY : y = 0 ∨ y = 1 := by omega
  rcases choice with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> rcases casesY with rfl|rfl <;> omega

end ORProof.Regret
run_cmd ORProof.audit `ORProof.Regret.extend
run_cmd ORProof.audit `ORProof.Regret.delta
run_cmd ORProof.audit `ORProof.Regret.levels
run_cmd ORProof.audit `ORProof.Regret.least
