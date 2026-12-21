import ORProof.Semantics

namespace ORProof.Transition
open ORProof.Semantics

def Included (a b : Task) : Prop :=
  ∀ p, (problem a).feasible () p → (problem b).feasible () p

def Outside (a b : Task) (p : Point) : Prop :=
  (problem a).feasible () p ∧ ¬(problem b).feasible () p

theorem includeBox (a b : Task) (same : a.variables = b.variables)
    (all : (box a.variables).all (fun p => !safe a p || safe b p) = true) :
    Included a b := by
  rintro p ⟨mem, ok⟩
  have step := List.all_eq_true.mp all p ((coverage _ _).mpr mem)
  exact ⟨same ▸ mem, by simpa [ok] using step⟩

theorem outsideBox (a b : Task) (p : Point) (mem : p ∈ box a.variables)
    (ok : safe a p = true) (bad : safe b p = false) : Outside a b p := by
  refine ⟨⟨(coverage _ _).mp mem, ok⟩, ?_⟩
  rintro ⟨_, h⟩
  simp [bad] at h

def Preserved (t : Task) (value : Int) : Prop :=
  ∀ p, (problem t).feasible () p → better t value (cost t p) = true

theorem passBound (old new : Task) (p : Point) (b : Int)
    (claim : Claim old p b) (sub : Included new old)
    (obj : new.objective = old.objective) (offset : new.constant = old.constant)
    (direction : new.direction = old.direction) (unit : new.unit = old.unit) :
    new.unit = old.unit ∧ Preserved new b := by
  refine ⟨unit, ?_⟩
  intro y hy
  have h := claim.2.2.2 y (sub y hy)
  change better old (cost old p) (cost old y) = true at h
  rw [claim.2.1] at h
  simpa [cost, better, obj, offset, direction] using h

theorem passEmpty (old new : Task) (none : Impossible old) (sub : Included new old)
    (validNew : valid new = true) : Impossible new :=
  ⟨validNew, fun p hp => none.2 p (sub p hp)⟩

theorem recheck (t : Task) (p : Point) (ok : Bool) (v : Int)
    (mem : p ∈ box t.variables) (s : safe t p = ok) (c : cost t p = v) :
    ((problem t).feasible () p ↔ ok = true) ∧ cost t p = v := by
  exact ⟨⟨fun h => s ▸ h.2, fun h => ⟨(coverage _ _).mp mem, s.trans h⟩⟩, c⟩

theorem tied (t : Task) (p q : Point) (b : Int) (h : Claim t q b)
    (ok : (problem t).feasible () p) (eq : cost t p = b) : Claim t p b := by
  refine ⟨h.1, eq, ok, ?_⟩
  intro y hy
  have step := h.2.2.2 y hy
  change better t (cost t q) (cost t y) = true at step
  change better t (cost t p) (cost t y) = true
  rwa [eq, ← h.2.1]

def saving (t : Task) (p : Point) (b : Int) : Int :=
  if t.direction == "maximize" then b - cost t p else cost t p - b

def Displaced (t : Task) (p q : Point) (b gap : Int) : Prop :=
  Possible t p ∧ ¬ (problem t).Optimal () p ∧ Claim t q b ∧
    saving t p b = gap ∧ 0 < gap

theorem displaced (t : Task) (p q : Point) (b gap : Int) (h : Claim t q b)
    (ok : (problem t).feasible () p) (diff : saving t p b = gap) (pos : 0 < gap) :
    Displaced t p q b gap := by
  refine ⟨⟨h.1, ok⟩, ?_, h, diff, pos⟩
  intro opt
  have step := opt.2 q h.2.2.1
  change better t (cost t p) (cost t q) = true at step
  rw [h.2.1] at step
  unfold better at step
  unfold saving at diff
  split at step <;> split at diff <;> simp_all <;> omega

theorem invalid (t : Task) (p : Point) (bad : ¬ (problem t).feasible () p) :
    ¬ (problem t).feasible () p ∧ ¬ (problem t).Optimal () p :=
  ⟨bad, fun h => bad h.1⟩

end ORProof.Transition
