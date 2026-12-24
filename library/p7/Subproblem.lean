import ORProof.Semantics

namespace ORProof.Subproblem
open Transform Semantics

variable {X Y Z : Type} {p : Model X} {q : Model Y} {r : Model Z}

/-- A solution carries a global bound, even when selected by an external solver. -/
structure Solution (m : Model X) where
  point : X
  feasible : m.feasible point
  lower : Bound m (m.cost point)

/-- The forward obligation covers every feasible original alternative.
    The reverse obligation covers every feasible child, including nonoptimal ties. -/
structure Reduction (parent : Model X) (child : Model Y) where
  back : Y → X
  transfer : Int → Int
  monotone : Monotone transfer
  forward : Relaxes parent child (fun _ _ => True) transfer
  reverse : Recovers parent child (fun _ _ => True) transfer back

def Reduction.recover (d : Reduction p q) (s : Solution q) : Solution p where
  point := d.back s.point
  feasible := (d.reverse _ s.feasible).1
  lower := fun x hx => Int.le_trans (d.reverse _ s.feasible).2.2
    (liftBound d.forward d.monotone s.lower x hx)

def Reduction.compose (a : Reduction p q) (b : Reduction q r) : Reduction p r where
  back := a.back ∘ b.back
  transfer := a.transfer ∘ b.transfer
  monotone := fun _ _ h => a.monotone _ _ (b.monotone _ _ h)
  forward := by
    intro x hx
    obtain ⟨z,hz,_,h⟩ := forwardTrans a.forward b.forward a.monotone x hx
    exact ⟨z,hz,trivial,h⟩
  reverse := by
    intro z hz
    obtain ⟨hx,_,h⟩ := recoveryTrans a.reverse b.reverse a.monotone z hz
    exact ⟨hx,trivial,h⟩

theorem compose_point (a : Reduction p q) (b : Reduction q r) (s : Solution r) :
    ((a.compose b).recover s).point = (a.recover (b.recover s)).point := rfl

/-- A prior certified choice determines both the next model and its recovery obligations. -/
structure Continuation (parent : Model X) (first : Model Y) (Z : Type) where
  child : Solution first → Model Z
  reduce : ∀ s, Reduction parent (child s)

def Continuation.finish (d : Continuation p q Z) (s : Solution q)
    (answer : Solution (d.child s)) : Solution p := (d.reduce s).recover answer

def normalized (t : Task) : Model Point where
  feasible := Possible t
  cost := fun x => if t.direction == "maximize" then -(cost t x) else cost t x

theorem original (t : Task) (s : Solution (normalized t)) :
    Claim t s.point (cost t s.point) := by
  refine ⟨s.feasible.1, rfl, s.feasible.2, ?_⟩
  intro y hy
  have h := s.lower y ⟨s.feasible.1,hy⟩
  change better t (cost t s.point) (cost t y) = true
  simp only [normalized] at h
  unfold better
  split <;> split at h <;> simp_all

end ORProof.Subproblem
