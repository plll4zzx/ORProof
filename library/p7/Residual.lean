namespace Residual
open ORProof Transform Subproblem

def interval (lo hi : Int) : Model Int := ⟨fun x => lo ≤ x ∧ x ≤ hi, id⟩

def least (lo hi : Int) (h : lo ≤ hi) : Solution (interval lo hi) :=
  ⟨lo, ⟨Int.le_refl _, h⟩, fun _ hx => hx.1⟩

theorem unique (lo hi : Int) (h : lo ≤ hi) (s : Solution (interval lo hi)) :
    s.point = lo := Int.le_antisymm (s.lower lo ⟨Int.le_refl _,h⟩) s.feasible.1

def meets (x y demand : Int) : Prop := demand ≤ x + y

def residual (x demand limit : Int) : Model Int :=
  ⟨fun y => 0 ≤ y ∧ y ≤ limit ∧ meets x y demand, fun y => 2*x + y⟩

theorem enough (x y demand : Int) (h : meets x y demand) : demand - x ≤ y := by
  unfold meets at h
  omega

def fill (x demand limit : Int) (h : x ≤ demand) (cap : demand - x ≤ limit) :
    Solution (residual x demand limit) where
  point := demand - x
  feasible := ⟨by omega, cap, show demand ≤ x + (demand - x) by omega⟩
  lower := by
    intro y hy
    exact Int.add_le_add_left (enough _ _ _ hy.2.2) _

end Residual
