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

end ORProof.Transition
