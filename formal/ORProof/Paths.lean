import ORProof.Audit

/- A loop head may have several back edges, early exits, and finite choices.
   A missing edge is a blocked execution, never a successful leaf. -/
namespace ORProof.Paths

def enabled (n : Nat) (g : Int → Prop) (a : Int) := 0 ≤ a ∧ a < (n : Int) ∧ g a

inductive Tree (S : Type) where
  | back : S → Tree S
  | answer : Int → Tree S
  | stuck : Tree S
  | test : Prop → Tree S → Tree S → Tree S
  | offer : Nat → (Int → Prop) → (Int → Tree S) → Tree S → Tree S

variable {S : Type}

def wp (again : S → Prop) (post : Int → Prop) : Tree S → Prop
  | .back s => again s
  | .answer x => post x
  | .stuck => False
  | .test b l r => (b → wp again post l) ∧ (¬b → wp again post r)
  | .offer n g k fallback =>
      (∀ a, enabled n g a → wp again post (k a)) ∧
      ((¬∃ a, enabled n g a) → wp again post fallback)

theorem strengthen {P Q : S → Prop} (post : Int → Prop) (t : Tree S)
    (step : ∀ s, P s → Q s) (ok : wp P post t) : wp Q post t := by
  induction t with
  | back s => exact step s ok
  | answer _ => exact ok
  | stuck => exact ok
  | test _ _ _ l r => exact ⟨fun b => l (ok.1 b), fun b => r (ok.2 b)⟩
  | offer _ _ _ _ k f => exact ⟨fun a h => k a (ok.1 a h), fun h => f (ok.2 h)⟩

/-- A visit includes checking the assertions at the head and choosing the exit. -/
def Within (body : S → Tree S) (inv : S → Prop) (rank : S → Int)
    (post : Int → Prop) : Nat → S → Prop
  | 0, _ => False
  | k+1, s => inv s ∧ 0 ≤ rank s ∧
      wp (fun t => rank t < rank s ∧ Within body inv rank post k t) post (body s)

theorem total (body : S → Tree S) (inv : S → Prop) (rank : S → Int)
    (post : Int → Prop) (start : S)
    (init : inv start) (natural : ∀ s, inv s → 0 ≤ rank s)
    (paths : ∀ s, inv s → wp (fun t => inv t ∧ rank t < rank s) post (body s)) :
    Within body inv rank post ((rank start).toNat + 1) start := by
  suffices ∀ k s, inv s → (rank s).toNat < k → Within body inv rank post k s from
    this _ _ init (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro s _ h; omega
  | succ k ih =>
    intro s hs bound
    refine ⟨hs, natural s hs, strengthen _ _ ?_ (paths s hs)⟩
    rintro t ⟨ht, lt⟩
    have := natural t ht
    exact ⟨lt, ih _ ht (by omega)⟩

/-- The first minimum wins, as in the executable ascending-range selector. -/
def pick (score : Int → Int) : List Int → Option Int
  | [] => none
  | x :: xs =>
    match pick score xs with
    | none => some x
    | some y => if score x ≤ score y then some x else some y

def Best (score : Int → Int) (xs : List Int) : Option Int → Prop
  | none => xs = []
  | some a => a ∈ xs ∧ ∀ b ∈ xs, score a ≤ score b

theorem pick_spec (score : Int → Int) (xs : List Int) : Best score xs (pick score xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [pick]
    cases e : pick score xs with
    | none =>
      rw [e] at ih
      change xs = [] at ih
      simp [Best, ih]
    | some y =>
      rw [e] at ih
      obtain ⟨mem, opt⟩ := ih
      simp only
      split
      · rename_i le
        refine ⟨List.mem_cons_self, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact Int.le_refl _
        · exact Int.le_trans le (opt z hz)
      · rename_i gt
        refine ⟨List.mem_cons_of_mem _ mem, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · omega
        · exact opt z hz

open Classical in
noncomputable def options (n : Nat) (g : Int → Prop) :=
  ((List.range n).map (fun i : Nat => (i : Int))).filter (fun a => decide (g a))

theorem allowed (n : Nat) (g : Int → Prop) (a : Int) :
    a ∈ options n g ↔ enabled n g a := by
  simp only [options, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq, enabled]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, h⟩
    exact ⟨by omega, by omega, h⟩
  · rintro ⟨ha, hb, h⟩
    exact ⟨⟨a.toNat, by omega, by omega⟩, h⟩

def Selection (n : Nat) (g : Int → Prop) (score : Int → Int) : Prop :=
  match pick score (options n g) with
  | none => ¬∃ a, enabled n g a
  | some a => enabled n g a ∧ ∀ b, enabled n g b → score a ≤ score b

theorem selector (n : Nat) (g : Int → Prop) (score : Int → Int) :
    Selection n g score := by
  have h := pick_spec score (options n g)
  unfold Selection
  cases e : pick score (options n g) with
  | none =>
    rw [e] at h
    change options n g = [] at h
    rintro ⟨a, ha⟩
    have := (allowed n g a).mpr ha
    simp [h] at this
  | some a =>
    rw [e] at h
    exact ⟨(allowed n g a).mp h.1, fun b hb => h.2 b ((allowed n g b).mpr hb)⟩

end ORProof.Paths
