import ORProof.Indexed
import ORProof.Audit

namespace Matching
open ORProof.Indexed ORProof.Loop

structure Graph where
  n : Nat
  m : Nat
  left : Vec
  right : Vec
  distinct : ∀ e, e < m → left e < right e
  valid : ∀ e, e < m → right e < n

variable (g : Graph)

def binary (s : Vec) := ∀ i, i < g.n → s i ≤ 1
def count (s : Vec) := sumN g.n s
def covers (s : Vec) := ∀ e, e < g.m → 1 ≤ s (g.left e) + s (g.right e)
def free (s : Vec) (e : Nat) := s (g.left e) + s (g.right e) = 0
def deficit (s : Vec) (e : Nat) := 1 - (s (g.left e) + s (g.right e))
def add (s : Vec) (e : Nat) := put (put s (g.left e) 1) (g.right e) 1
def mass (s y : Vec) := sumN g.n (fun i => s i * y i)

/-- A comparison cover pays at least one new vertex for every two we add. -/
def inv (s : Vec) :=
  binary g s ∧ ∀ y, covers g y → count g s ≤ 2 * mass g s y

def machine : Machine Vec Nat Vec where
  safe := fun s => binary g s ∧ count g s ≤ g.n
  guard := fun s => 0 < peak g.m (deficit g s)
  allowed := fun s e => e < g.m ∧ free g s e
  step := add g
  answer := id

def guarantee (s : Vec) :=
  binary g s ∧ covers g s ∧ ∀ y, covers g y → count g s ≤ 2 * count g y

theorem massPut (s y : Vec) (i : Nat) (hi : i < g.n) (hz : s i = 0) :
    mass g (put s i 1) y = mass g s y + y i := by
  unfold mass
  have eq : (fun j => put s i 1 j * y j) =
      (fun j => s j * y j + (if j = i then y i else 0)) := by
    funext j
    by_cases h : j = i
    · subst j; simp [put, hz]
    · simp [put, h]
  rw [eq, sumAdd, sumOne i (y i) hi]

theorem gain (s y : Vec) (e : Nat) (he : e < g.m) (empty : free g s e) :
    mass g (add g s e) y = mass g s y + y (g.left e) + y (g.right e) := by
  have h := g.distinct e he
  have k := g.valid e he
  unfold free at empty
  have z : put s (g.left e) 1 (g.right e) = 0 := by
    rw [put, if_neg (by omega)]
    omega
  rw [add, massPut g _ _ _ k z, massPut g _ _ _ (by omega) (by omega)]

theorem costStep (s : Vec) (e : Nat) (he : e < g.m) (empty : free g s e) :
    count g (add g s e) = count g s + 2 := by
  simpa [mass, count, Nat.add_assoc] using gain g s (fun _ => 1) e he empty

theorem bounded (s : Vec) (h : binary g s) : count g s ≤ g.n := by
  have one : ∀ n, sumN n (fun _ => 1) = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [sumN, ih]
  exact Nat.le_trans (sumMono h) (Nat.le_of_eq (one g.n))

theorem keep (s : Vec) (e : Nat) (h : inv g s) (he : e < g.m) (empty : free g s e) :
    inv g (add g s e) := by
  constructor
  · intro i hi
    have old := h.1 i hi
    unfold add put
    split
    · exact Nat.le_refl _
    · split <;> omega
  · intro y hy
    rw [costStep g s e he empty, gain g s y e he empty]
    have before := h.2 y hy
    have pay := hy e he
    omega

theorem enabled (s : Vec) :
    (machine g).guard s ↔ ∃ e, (machine g).allowed s e := by
  change 0 < peak g.m (deficit g s) ↔ ∃ e, e < g.m ∧ free g s e
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have empty : peak g.m (deficit g s) ≤ 0 := by
      apply peakLe
      intro i hi
      have bad : ¬ free g s i := fun eq => no ⟨i, hi, eq⟩
      unfold deficit
      unfold free at bad
      omega
    omega
  · rintro ⟨e, he, ok⟩
    have low := lePeak (v := deficit g s) he
    unfold free at ok
    simp [deficit, ok] at low
    exact low

theorem rules : Obligations (machine g) (guarantee g) (inv g) (fun s => g.n - count g s) := by
  constructor
  · exact fun s h => ⟨h.1, bounded g s h.1⟩
  · exact fun s _ => (enabled g s).mp
  · exact fun s e h _ ok => keep g s e h ok.1 ok.2
  · intro s e h _ ok
    change g.n - count g (add g s e) < g.n - count g s
    have k := bounded g _ (keep g s e h ok.1 ok.2).1
    have step := costStep g s e ok.1 ok.2
    omega
  · intro s h stop
    change guarantee g s
    refine ⟨h.1, ?_, ?_⟩
    · intro e he
      have no : ¬ free g s e := fun z => stop ((enabled g s).mpr ⟨e, he, z⟩)
      unfold free at no
      omega
    · intro y hy
      have le : mass g s y ≤ count g y := by
        apply sumMono
        intro i hi
        simpa using Nat.mul_le_mul_right (y i) (h.1 i hi)
      have base := h.2 y hy
      omega

theorem allChoices : Within (machine g) (guarantee g) (g.n + 1) (fun _ => 0) := by
  have start : inv g (fun _ => 0) := by
    constructor
    · exact fun _ _ => Nat.zero_le _
    · intro y _
      simp [count, sumZero]
  simpa [count, sumZero] using sound _ _ (rules g) _ start

run_cmd ORProof.audit `Matching.gain
run_cmd ORProof.audit `Matching.keep
run_cmd ORProof.audit `Matching.enabled
run_cmd ORProof.audit `Matching.rules
run_cmd ORProof.audit `Matching.allChoices
end Matching
