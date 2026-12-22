/- Connect a nonnegative integer box to the existing fixed-task semantics.
   The first coordinate is fixed, not a free choice. -/
namespace ORProof.SparseFixed
open ORProof.SparseScale ORProof.ImpliedBox

def radix : Int := 1000000

def pack (v : List Nat) : List Int := radix :: v.map Int.ofNat

def dense (n : Nat) (f : Form) : List Int :=
  addRow 1 (List.replicate (n+1) 0) f.2

def split (n : Nat) (f : Form) : List Int × Int :=
  let cs := dense n f
  let b := cs.headD 0
  ((b / radix) :: cs.tail, b % radix)

private theorem zeros (x : Point) (n : Nat) : dot x (List.replicate n 0) = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, dot, ih]

theorem denseValue (x : Point) (n : Nat) (f : Form) :
    dot x (dense n f) = cleared x f.2 := by
  simp [dense, dotRow, zeros]

private theorem tailDot (v : List Nat) (cs : List Int) :
    Semantics.dot cs (v.map Int.ofNat) = dot (fun j => vec 1 v (j+1)) cs := by
  induction cs generalizing v with
  | nil => simp [Semantics.dot, dot]
  | cons a cs ih =>
    cases v with
    | nil =>
      have h := ih []
      simp [Semantics.dot, vec] at h
      simp [Semantics.dot, dot, vec, ← h]
    | cons b bs =>
      rw [List.map_cons, Semantics.dot, dot, ih]
      simp [vec, List.getD_cons_succ]

theorem splitValue (n : Nat) (f : Form) (v : List Nat) :
    Semantics.dot (split n f).1 (pack v) + (split n f).2 = cleared (vec 1 v) f.2 := by
  rw [← denseValue _ n]
  unfold split pack
  cases dense n f with
  | nil => simp [Semantics.dot, dot]
  | cons a cs =>
    have h := Int.ediv_add_emod a radix
    rw [Int.mul_comm] at h
    simp only [List.headD_cons, List.tail_cons, Semantics.dot, dot, tailDot]
    rw [show vec 1 v 0 = 1 by rfl, Int.mul_one]
    omega

def vars (j : Nat) : List Nat → List Semantics.Variable
  | [] => []
  | b :: bs => ⟨"x" ++ toString j, 0, b⟩ :: vars (j+1) bs

def rules (n i : Nat) : List Form → List Semantics.Row
  | [] => []
  | f :: fs =>
    ⟨"r" ++ toString i, (split n f).1, "le", -(split n f).2⟩ :: rules n (i+1) fs

def task (m : Model) (us : List Nat) : Semantics.Task :=
  ⟨"orproof.fixed.v1", "scaled_mps", "fixed_all", "complete", "feasible",
    ⟨"anchor", radix, radix⟩ :: vars 1 us, [⟨"base", rules m.n 1 m.rows⟩],
    "minimize", (split m.n m.cost).1, (split m.n m.cost).2⟩

theorem objective (m : Model) (us v : List Nat) :
    Semantics.cost (task m us) (pack v) = cleared (vec 1 v) m.cost.2 :=
  splitValue m.n m.cost v

private theorem safeRows (n i : Nat) (fs : List Form) (v : List Nat) :
    Semantics.accepts ⟨"base", rules n i fs⟩ (pack v) = true ↔
      ∀ f ∈ fs, cleared (vec 1 v) f.2 ≤ 0 := by
  induction fs generalizing i with
  | nil => simp [Semantics.accepts, rules]
  | cons f fs ih =>
    have h := ih (i+1)
    unfold Semantics.accepts at *
    simp only [rules, List.all_cons, Bool.and_eq_true, List.forall_mem_cons, h]
    have := splitValue n f v
    simp only [show ("le" == "ge") = false by rfl, Bool.false_eq_true, if_false, decide_eq_true_eq]
    exact and_congr (by omega) Iff.rfl

theorem safe {m : Model} (ok : valid m = true) (us v : List Nat) :
    Semantics.safe (task m us) (pack v) = true ↔ feasible m (vec 1 v) := by
  have nn : ∀ j, 0 ≤ vec 1 v j := by intro j; cases j <;> simp [vec]
  simp only [Semantics.safe, task, List.all_cons, List.all_nil, Bool.and_true, safeRows,
             feasible, forall_const, nn, show vec 1 v 0 = 1 by rfl, true_and, ← onRows ok, passes,
             List.all_eq_true, decide_eq_true_eq]

private theorem insideStep (u b : Nat) (us bs : List Nat) :
    inside (u :: us) (vec 1 (b :: bs)) ↔ b ≤ u ∧ inside us (vec 1 bs) := by
  constructor
  · intro h
    constructor
    · have := h 0 u rfl
      simpa [vec] using this
    · intro j a ha
      simpa [vec] using h (j+1) a (by simpa using ha)
  · rintro ⟨hb, ht⟩ j a ha
    cases j with
    | zero =>
      simp at ha
      simpa [vec, ← ha] using hb
    | succ j => simpa [vec] using ht j a (by simpa using ha)

private theorem variables (i : Nat) (us bs : List Nat) :
    Semantics.inside (vars i us) (bs.map Int.ofNat) ↔
    bs.length = us.length ∧ inside us (vec 1 bs) := by
  induction us generalizing i bs with
  | nil => cases bs <;> simp [vars, Semantics.inside, inside]
  | cons u us ih =>
    cases bs with
    | nil => simp [vars, Semantics.inside]
    | cons b bs =>
      simp [vars, Semantics.inside, ih, insideStep, and_left_comm]

private theorem unpack (i : Nat) (us : List Nat) (xs : List Int)
    (h : Semantics.inside (vars i us) xs) :
    ∃ v : List Nat, xs = v.map Int.ofNat := by
  induction us generalizing i xs with
  | nil =>
    cases xs with
    | nil => exact ⟨[], rfl⟩
    | cons => simp [vars, Semantics.inside] at h
  | cons b us ih =>
    cases xs with
    | nil => simp [vars, Semantics.inside] at h
    | cons x xs =>
      simp only [vars, Semantics.inside] at h
      obtain ⟨v, rfl⟩ := ih (i+1) xs h.2.2
      exact ⟨x.toNat :: v, by simp [Int.toNat_of_nonneg h.1]⟩

theorem packed {m : Model} (ok : valid m = true) (us v : List Nat) :
    (Semantics.problem (task m us)).feasible () (pack v) ↔
      (v.length = us.length ∧ inside us (vec 1 v)) ∧ feasible m (vec 1 v) := by
  change (Semantics.inside _ _ ∧ Semantics.safe _ _ = true) ↔ _
  rw [safe ok]
  simp only [task, pack, Semantics.inside, Int.le_refl, true_and, variables]

theorem recover {m : Model} {us : List Nat} {y : List Int}
    (h : (Semantics.problem (task m us)).feasible () y) : ∃ v, y = pack v := by
  have hmem := h.1
  cases y with
  | nil => simp [task, Semantics.inside] at hmem
  | cons x xs =>
    simp only [task, Semantics.inside] at hmem
    obtain ⟨v, rfl⟩ := unpack 1 us xs hmem.2.2
    have : x = radix := by omega
    exact ⟨v, by rw [this]; rfl⟩

private theorem ordering {m : Model} (ok : valid m = true) (us x y : List Nat) :
    (Semantics.problem (task m us)).noWorse
      (Semantics.cost (task m us) (pack x)) (Semantics.cost (task m us) (pack y)) ↔
      betterEq m (vec 1 x) (vec 1 y) := by
  rw [objective, objective]
  have hc := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  simp only [Semantics.problem, Semantics.better, task, betterEq, order hc,
    show ("minimize" == "maximize") = false by rfl, Bool.false_eq_true, if_false,
    decide_eq_true_eq]

/-- The auxiliary coordinate is forced. Ties in either model are preserved. -/
theorem fixedOptima {m : Model} {us : List Nat} (ok : valid m = true)
    (len : us.length = m.n) (v : List Nat) :
    (Semantics.problem (task m us)).Optimal () (pack v) ↔
      v.length = m.n ∧ finiteBest m us (vec 1 v) := by
  constructor
  · rintro ⟨hv, opt⟩
    obtain ⟨⟨vl, vb⟩, vf⟩ := (packed ok us v).mp hv
    refine ⟨vl.trans len, vf, vb, ?_⟩
    intro w wl wb wf
    apply (ordering ok us v w).mp
    exact opt _ ((packed ok us w).mpr ⟨⟨wl.trans len.symm, wb⟩, wf⟩)
  · rintro ⟨vl, vf, vb, opt⟩
    refine ⟨(packed ok us v).mpr ⟨⟨vl.trans len.symm, vb⟩, vf⟩, ?_⟩
    intro y hy
    obtain ⟨w, rfl⟩ := recover hy
    obtain ⟨⟨wl, wb⟩, wf⟩ := (packed ok us w).mp hy
    exact (ordering ok us v w).mpr (opt w (wl.trans len) wb wf)

theorem toSource {m : Model} {s : SparseInput.Source} {c : Certificate} {z : Point}
    {t : Semantics.Task} (src : SparseInput.lower s = m)
    (ok : valid m = true) (h : accepts m z c = true) (hz : feasible m z)
    (compiled : t = task m c.upper) (y : List Int) :
    (Semantics.problem t).Optimal () y ↔
      ∃ v : List Nat, y = pack v ∧ v.length = s.columns.length ∧ SparseInput.best s (vec 1 v) := by
  subst t
  have len : c.upper.length = m.n := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).2
  have n : s.columns.length = m.n := by rw [← src]; rfl
  have link (v : List Nat) := (SparseInput.originalBest src (vec 1 v)).trans (transfer ok h hz _)
  constructor
  · intro best
    obtain ⟨v, rfl⟩ := recover best.1
    obtain ⟨vl, opt⟩ := (fixedOptima ok len v).mp best
    exact ⟨v, rfl, vl.trans n.symm, (link v).mpr opt⟩
  · rintro ⟨v, rfl, vl, opt⟩
    exact (fixedOptima ok len v).mpr ⟨vl.trans n, (link v).mp opt⟩

theorem candidate {m : Model} {c : Certificate} {v : List Nat}
    {t : Semantics.Task} (ok : valid m = true) (h : accepts m (vec 1 v) c = true)
    (hz : feasible m (vec 1 v)) (len : v.length = m.n)
    (compiled : t = task m c.upper) (ht : Semantics.valid t = true) :
    Semantics.Possible t (pack v) := by
  subst t
  have count : c.upper.length = m.n := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).2
  exact ⟨ht, (packed ok c.upper v).mpr
    ⟨⟨len.trans count.symm, bounded ok h hz (.inr (Int.le_refl _))⟩, hz⟩⟩

end ORProof.SparseFixed
