import ORProof.Audit

/- Maximum weight independent set on a path. Every plan includes its witness.
   A blocked vertex must be skipped because its predecessor was picked. -/
namespace ORProof.SparsePath

structure Plan where
  value : Nat
  mask : List Bool
  deriving DecidableEq, Repr

def skip (p : Plan) : Plan := ⟨p.value, false :: p.mask⟩
def take (w : Nat) (p : Plan) : Plan := ⟨w+p.value, true :: p.mask⟩

inductive Valid : Bool → List Nat → Plan → Prop
  | nil (b) : Valid b [] ⟨0,[]⟩
  | pass {ws p} (b w) : Valid false ws p → Valid b (w :: ws) (skip p)
  | pick {ws p} (w) : Valid true ws p → Valid false (w :: ws) (take w p)

def Best (b : Bool) (ws : List Nat) (p : Plan) : Prop :=
  Valid b ws p ∧ ∀ q, Valid b ws q → q.value ≤ p.value

structure State where
  free : Plan
  blocked : Plan
  updates : Nat

def advance (w : Nat) (s : State) : State :=
  let a := skip s.free
  let b := take w s.blocked
  ⟨if a.value < b.value then b else a, a, s.updates+1⟩

def solve : List Nat → State
  | [] => ⟨⟨0,[]⟩,⟨0,[]⟩,0⟩
  | w :: ws => advance w (solve ws)

theorem correct (ws : List Nat) :
    Best false ws (solve ws).free ∧ Best true ws (solve ws).blocked ∧
    (solve ws).updates = ws.length := by
  induction ws with
  | nil =>
    have base (b) : Best b [] ⟨0,[]⟩ := by
      refine ⟨.nil b,?_⟩
      intro q h
      cases h
      exact Nat.le_refl _
    exact ⟨base false,base true,rfl⟩
  | cons w ws ih =>
    obtain ⟨f,b,n⟩ := ih
    have block : Best true (w::ws) (skip (solve ws).free) := by
      refine ⟨.pass _ _ f.1,?_⟩
      intro q h
      cases h with
      | pass _ _ h => simpa only [skip] using f.2 _ h
    refine ⟨?_,block,by simp [solve,advance,n]⟩
    simp only [solve,advance]
    split
    · rename_i lt
      refine ⟨.pick _ b.1,?_⟩
      intro q h
      cases h with
      | pass _ _ h => have hi := f.2 _ h; exact Nat.le_trans hi (Nat.le_of_lt lt)
      | pick _ h => exact Nat.add_le_add_left (b.2 _ h) _
    · rename_i ge
      refine ⟨.pass _ _ f.1,?_⟩
      intro q h
      cases h with
      | pass _ _ h => simpa only [skip] using f.2 _ h
      | pick _ h => exact Nat.le_trans (Nat.add_le_add_left (b.2 _ h) w) (Nat.le_of_not_lt ge)

-- An executable right fold with a shared pair of suffix plans.
def run (ws : List Nat) := ws.foldr advance (solve [])

theorem implementation (ws : List Nat) : run ws = solve ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => exact congrArg (advance w) ih

theorem result (ws : List Nat) :
    Best false ws (run ws).free ∧ (run ws).updates = ws.length := by
  rw [implementation]
  exact ⟨(correct ws).1,(correct ws).2.2⟩

end ORProof.SparsePath
