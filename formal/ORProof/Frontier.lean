import ORProof.Regions
import ORProof.Loop

/- Costs are normalized to minimization. A live set is the union of the
   feasible points in pending regions. The incumbent need not be unique. -/
namespace ORProof.Frontier

open ORProof.Regions

variable {X : Type} {c : X → Int} {root live part rest : X → Prop}
variable {best next : Option X} {p : X}

def Beaten (c : X → Int) (best : Option X) (x : X) : Prop :=
  ∃ y, best = some y ∧ c y ≤ c x

structure Safe (c : X → Int) (root live : X → Prop) (best : Option X) : Prop where
  witness : ∀ y, best = some y → root y
  cover : ∀ x, root x → live x ∨ Beaten c best x

theorem start : Safe c root root none :=
  ⟨by simp, fun _ h => Or.inl h⟩

theorem replace (s : Safe c root live best)
    (focus : ∀ x, live x → rest x ∨ part x)
    (witness : ∀ y, next = some y → root y)
    (monotone : ∀ x, Beaten c best x → Beaten c next x)
    (close : ∀ x, part x → Beaten c next x) : Safe c root rest next := by
  refine ⟨witness, ?_⟩
  intro x hx
  rcases s.cover x hx with h | h
  · exact (focus x h).imp_right (close x)
  · exact Or.inr (monotone x h)

def valuesIn (lo hi : Int) : List Int :=
  (List.range (hi - lo + 1).toNat).map fun (i : Nat) => lo + (i : Int)

theorem exactRange (lo hi v : Int) : v ∈ valuesIn lo hi ↔ lo ≤ v ∧ v ≤ hi := by
  unfold valuesIn
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi', rfl⟩
    rw [List.mem_range] at hi'
    omega
  · intro h
    exact ⟨(v - lo).toNat, List.mem_range.mpr (by omega), by omega⟩

theorem splitMass (rest count width factor : Nat)
    (positive : 0 < factor) (pending : count ≤ rest) :
    count + width ≤ rest + width * factor := by
  have h := Nat.mul_le_mul_left width (show 1 ≤ factor by omega)
  rw [Nat.mul_one] at h
  omega

theorem split {axis : X → Int} {lo hi : Int} {values : List Int}
    (s : Safe c root live best) (focus : ∀ x, live x → rest x ∨ part x)
    (box : ∀ x, part x → lo ≤ axis x ∧ axis x ≤ hi)
    (complete : ∀ v, lo ≤ v → v ≤ hi → v ∈ values) :
    Safe c root (fun x => rest x ∨ ∃ v ∈ values, part x ∧ axis x = v) best := by
  refine ⟨s.witness, ?_⟩
  intro x hx
  rcases s.cover x hx with h | h
  · rcases focus x h with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨axis x, complete _ (box x h).1 (box x h).2, h, rfl⟩)
  · exact Or.inr h

theorem exclude (s : Safe c root live best) (focus : ∀ x, live x → rest x ∨ part x)
    (empty : Empty part) : Safe c root rest best :=
  replace s focus s.witness (fun _ h => h) (fun x h => (empty x h).elim)

theorem prune {l : Int} (s : Safe c root live (some p))
    (focus : ∀ x, live x → rest x ∨ part x)
    (bound : Bound c part l) (cut : c p ≤ l) : Safe c root rest (some p) :=
  replace s focus s.witness (fun _ h => h)
    (fun x h => ⟨p, rfl, Int.le_trans cut (bound x h)⟩)

theorem visit (s : Safe c root live best) (focus : ∀ x, live x → rest x ∨ part x)
    (singleton : ∀ x, part x → x = p) (valid : root p)
    (better : ∀ y, best = some y → c p ≤ c y) : Safe c root rest (some p) := by
  apply replace s focus
  · intro y hy
    cases hy
    exact valid
  · rintro x ⟨y, hy, le⟩
    exact ⟨p, rfl, Int.le_trans (better y hy) le⟩
  · intro x hx
    exact ⟨p, rfl, by rw [singleton x hx]; exact Int.le_refl _⟩

theorem finish (s : Safe c root live (some p))
    (closed : ∀ x, live x → c p ≤ c x) : root p ∧ Bound c root (c p) := by
  refine ⟨s.witness p rfl, ?_⟩
  intro x hx
  rcases s.cover x hx with h | ⟨y, hy, le⟩
  · exact closed x h
  · cases hy
    exact le

theorem infeasible (s : Safe c root live none) (closed : Empty live) : Empty root := by
  intro x hx
  rcases s.cover x hx with h | ⟨_, h, _⟩
  · exact closed x h
  · cases h

theorem suspend {l : Int} (s : Safe c root live best)
    (remaining : Bound c live l) (known : ∀ y, best = some y → l ≤ c y) :
    Bound c root l := by
  intro x hx
  rcases s.cover x hx with h | ⟨y, hy, le⟩
  · exact remaining x h
  · exact Int.le_trans (known y hy) le

/-- Other unfixed axes contribute a common positive factor. -/
theorem splitRank (rest width factor : Nat) (positive : 0 < factor) :
    rest + width * factor < rest + (width + 1) * factor := by
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem eraseRank (rest weight : Nat) (positive : 0 < weight) :
    rest < rest + weight := by omega

end ORProof.Frontier

namespace ORProof.Frontier

open ORProof.Regions

variable {X : Type} {c : X → Int} {root : X → Prop}

/-- Mathematical state, independent of queue order and branching policy. -/
structure State (X : Type) where
  live : X → Prop
  best : Option X
  rank : Nat

def State.valid (s : State X) (c : X → Int) (root : X → Prop) :=
  Safe c root s.live s.best

inductive Move (c : X → Int) (root : X → Prop) : State X → State X → Prop where
  | branch {live rest part : X → Prop} {best : Option X} {lo hi : Int} {axis : X → Int}
      {r a : Nat} (focus : ∀ x, live x → rest x ∨ part x)
      (box : ∀ x, part x → lo ≤ axis x ∧ axis x ≤ hi)
      (positive : 0 < a) (free : lo < hi) :
      Move c root ⟨live,best,r + ((hi-lo+1).toNat + 1)*a⟩
        ⟨fun x => rest x ∨ ∃ v ∈ valuesIn lo hi, part x ∧ axis x = v,
         best,r + (hi-lo+1).toNat*a⟩
  | empty {live rest part : X → Prop} {best : Option X} {r a : Nat}
      (focus : ∀ x, live x → rest x ∨ part x)
      (gone : Empty part) (positive : 0 < a) :
      Move c root ⟨live,best,r+a⟩ ⟨rest,best,r⟩
  | cut {live rest part : X → Prop} {p : X} {l : Int} {r a : Nat}
      (focus : ∀ x, live x → rest x ∨ part x)
      (bound : Bound c part l) (dominated : c p ≤ l) (positive : 0 < a) :
      Move c root ⟨live,some p,r+a⟩ ⟨rest,some p,r⟩
  | improve {live rest part : X → Prop} {best : Option X} {p : X} {r : Nat}
      (focus : ∀ x, live x → rest x ∨ part x)
      (leaf : ∀ x, part x → x = p) (valid : root p)
      (better : ∀ y, best = some y → c p ≤ c y) :
      Move c root ⟨live,best,r+1⟩ ⟨rest,some p,r⟩

theorem Move.sound {s t : State X} (step : Move c root s t) (ok : s.valid c root) :
    t.valid c root ∧ t.rank < s.rank := by
  cases step with
  | branch h box pos _ =>
    exact ⟨split ok h box (fun v hv hw => (exactRange _ _ _).2 ⟨hv, hw⟩), splitRank _ _ _ pos⟩
  | empty h gone pos => exact ⟨exclude ok h gone, eraseRank _ _ pos⟩
  | cut h b d pos => exact ⟨prune ok h b d, eraseRank _ _ pos⟩
  | improve h leaf valid better =>
    exact ⟨visit ok h leaf valid better, Nat.lt_succ_self _⟩

inductive Result (X : Type) where
  | optimal (p : X)
  | infeasible
  | partialBound (best : Option X) (live : X → Prop) (lower : Int)

def Correct (c : X → Int) (root : X → Prop) (bounded : Prop) : Result X → Prop
  | .optimal p => root p ∧ Bound c root (c p)
  | .infeasible => Empty root
  | .partialBound best live l => bounded ∧ Safe c root live best ∧ Bound c root l

inductive Stop (c : X → Int) (bounded : Prop) : State X → Result X → Prop where
  | done {p : X} {live : X → Prop} {rank : Nat} (closed : ∀ x, live x → c p ≤ c x) :
      Stop c bounded ⟨live,some p,rank⟩ (.optimal p)
  | noneLeft {live : X → Prop} {rank : Nat} (closed : Empty live) :
      Stop c bounded ⟨live,none,rank⟩ .infeasible
  | pause {s : State X} {l : Int} (permitted : bounded) (pending : 0 < s.rank)
      (remaining : Bound c s.live l) (known : ∀ y, s.best = some y → l ≤ c y) :
      Stop c bounded s (.partialBound s.best s.live l)

theorem Stop.sound {s : State X} {bounded : Prop} {answer : Result X}
    (stop : Stop c bounded s answer) (ok : s.valid c root) : Correct c root bounded answer := by
  cases stop with
  | done closed => exact finish ok closed
  | noneLeft closed => exact infeasible ok closed
  | pause permit _ rest known => exact ⟨permit, ok, suspend ok rest known⟩

variable {S A : Type} {bounded : Prop}

/-- An implementation may carry a queue, a budget, or a search policy in S.
    The representation invariant is separate from mathematical coverage. -/
structure Refinement (c : X → Int) (root : X → Prop) (bounded : Prop)
    (m : Loop.Machine S A (Result X)) (view : S → State X) (rep : S → Prop) : Prop where
  safe : ∀ s, rep s → (view s).valid c root → m.safe s
  progress : ∀ s, rep s → (view s).valid c root → m.guard s → ∃ a, m.allowed s a
  step : ∀ s a, rep s → (view s).valid c root → m.guard s → m.allowed s a →
         rep (m.step s a) ∧ Move c root (view s) (view (m.step s a))
  exit : ∀ s, rep s → (view s).valid c root → ¬m.guard s → Stop c bounded (view s) (m.answer s)

theorem total {m : Loop.Machine S A (Result X)} {view : S → State X} {rep : S → Prop}
    (h : Refinement c root bounded m view rep) (s₀ : S)
    (init : rep s₀) (live : (view s₀).live = root) (fresh : (view s₀).best = none) :
    Loop.Within m (Correct c root bounded) ((view s₀).rank + 1) s₀ := by
  let inv := fun s => rep s ∧ (view s).valid c root
  have ok : inv s₀ := by
    refine ⟨init, ?_⟩
    unfold State.valid
    rw [live, fresh]
    exact start
  have obs : Loop.Obligations m (Correct c root bounded) inv (fun s => (view s).rank) := by
    constructor
    · exact fun s i => h.safe s i.1 i.2
    · exact fun s i => h.progress s i.1 i.2
    · intro s a i g ha
      obtain ⟨r, step⟩ := h.step s a i.1 i.2 g ha
      exact ⟨r, (step.sound i.2).1⟩
    · intro s a i g ha
      exact ((h.step s a i.1 i.2 g ha).2.sound i.2).2
    · exact fun s i g => (h.exit s i.1 i.2 g).sound i.2
  exact Loop.sound _ _ obs s₀ ok

end ORProof.Frontier
