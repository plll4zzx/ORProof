import ORProof.Loop

/- Executable specialization of a nondeterministic machine. The driver must
   enumerate every legal action. Its list order breaks ties in the score. -/
namespace ORProof.Refinement
open Loop

variable {S A R : Type}

def best (score : A → Int) : List A → Option A
  | [] => none
  | x :: xs =>
    match best score xs with
    | none => some x
    | some y => if score x ≤ score y then some x else some y

theorem bestSpec (score : A → Int) (xs : List A) :
    (best score xs = none → xs = []) ∧
    ∀ a, best score xs = some a → a ∈ xs ∧ ∀ b ∈ xs, score a ≤ score b := by
  induction xs with
  | nil => simp [best]
  | cons x xs ih =>
    cases e : best score xs with
    | none =>
      have h := ih.1 e
      subst xs
      simp [best]
    | some y =>
      have hy := ih.2 y e
      simp only [best, e]
      split
      · refine ⟨by simp, ?_⟩
        intro a ha
        cases ha
        refine ⟨List.mem_cons_self, ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with eq | mem
        · rw [eq]; exact Int.le_refl _
        · exact Int.le_trans (by assumption) (hy.2 b mem)
      · refine ⟨by simp, ?_⟩
        intro a ha
        cases ha
        refine ⟨List.mem_cons_of_mem x hy.1, ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with eq | mem
        · rw [eq]; omega
        · exact hy.2 b mem

structure Driver (m : Machine S A R) where
  guard : ∀ s, Decidable (m.guard s)
  legal : ∀ s a, Decidable (m.allowed s a)
  domain : List A
  cover : ∀ s a, m.allowed s a → a ∈ domain
  score : S → A → Int

variable {m : Machine S A R} (d : Driver m)

def select (s : S) : Option A :=
  best (d.score s) (d.domain.filter fun a => @decide (m.allowed s a) (d.legal s a))

theorem selectSpec (s : S) (enabled : ∃ a, m.allowed s a) :
    ∃ a, select d s = some a ∧ m.allowed s a ∧
         ∀ b, m.allowed s b → d.score s a ≤ d.score s b := by
  let xs := d.domain.filter fun a => @decide (m.allowed s a) (d.legal s a)
  have mem : ∀ a, a ∈ xs ↔ m.allowed s a := by
    intro a
    simp only [xs, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨d.cover s a h, h⟩⟩
  have spec := bestSpec (d.score s) xs
  unfold select
  change ∃ a, best (d.score s) xs = some a ∧ _
  cases e : best (d.score s) xs with
  | none =>
    obtain ⟨a, ha⟩ := enabled
    have hx := (mem a).mpr ha
    rw [spec.1 e] at hx
    contradiction
  | some a =>
    have h := spec.2 a e
    exact ⟨a, rfl, (mem a).mp h.1, fun b hb => h.2 b ((mem b).mpr hb)⟩

/-- One unit of fuel per loop-head observation, including exit. -/
def drive : Nat → S → Option (List A × R)
  | 0, _ => none
  | k+1, s =>
    letI := d.guard s
    if m.guard s then do
      let a ← select d s
      let (as, r) ← drive k (m.step s a)
      pure (a :: as, r)
    else some ([], m.answer s)

/-- The returned value and action history must describe the same complete run. -/
def Follows : S → List A → R → Prop
  | s, [], r => m.safe s ∧ ¬m.guard s ∧ r = m.answer s
  | s, a :: as, r =>
    m.safe s ∧ m.guard s ∧ m.allowed s a ∧
    (∀ b, m.allowed s b → d.score s a ≤ d.score s b) ∧
    Follows (m.step s a) as r

theorem transfer (post : R → Prop) (fuel : Nat) (s : S) (valid : Within m post fuel s) :
    ∃ as r, drive d fuel s = some (as, r) ∧ Follows d s as r ∧
      as.length + 1 ≤ fuel ∧ post r := by
  induction fuel generalizing s with
  | zero => exact False.elim valid
  | succ k ih =>
    letI := d.guard s
    by_cases h : m.guard s
    · obtain ⟨enabled, all⟩ := valid.2.1 h
      obtain ⟨a, pick, ha, minimal⟩ := selectSpec d s enabled
      obtain ⟨as, r, run, legal, bound, result⟩ := ih _ (all a ha)
      refine ⟨a :: as, r, ?_, ⟨valid.1, h, ha, minimal, legal⟩, Nat.succ_le_succ bound, result⟩
      simp [drive, h, pick, run]
    · exact ⟨[], m.answer s, by simp [drive, h], ⟨valid.1, h, rfl⟩, by simp, valid.2.2 h⟩

end ORProof.Refinement
