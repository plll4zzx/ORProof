namespace ORProof.CoverStack
open StackMachine Segment Indexed AllActions

/-- Extract the price from the decoded instruction. The equality below
    checks the rest of the program, including the guard and both writes. -/
def submittedPrice : Term :=
  match submitted.procs[0]'(by decide) |>.blocks[3]'(by decide) |>.instr with
  | .choose _ _ _ score _ => score
  | _ => .num 0

theorem translation : submitted = encoded := rfl

theorem layout : submitted.procs = [code uncovered submittedPrice] := rfl

theorem checked : StackPaths.Certified submitted false observed := by
  rw [translation]
  exact StackPaths.certified (by decide +kernel)

section
attribute [local irreducible] evalTerm program trial

def pricing (g : Matching.Graph) : {bill : Bill // Priced g submittedPrice bill} := by
  price_cover g

end

theorem choiceCost (g : Matching.Graph) (s : Vec) (a : Nat) :
    let f := point g s a
    let bill := (pricing g).val
    ∃ m w, StackPaths.menu (program g uncovered submittedPrice) f 1 edges uncovered submittedPrice
        (startWork f []) = some (m,w) ∧ ExactMenu (Matching.free g s) g.m m ∧
      w.counts.reads = 1 + g.m*6 + m.choices.length*bill.reads ∧
      w.counts.comparisons = g.m + m.choices.length*bill.comparisons + (m.choices.length-1) :=
  fullWork g submittedPrice (pricing g).property s a

theorem sourceRatio : typedGoal := by
  intro m n left right bound order _
  have hr : ∀ i, i < m → right i < n := by
    intro i hi
    have le := Nat.le_trans (lePeak hi) bound
    omega
  have distinct : ∀ i, i < m → left i < right i := by
    intro i hi
    have le := (maxNonpos _ _).mp order i hi
    change (↑(1 + left i) : Int) - ↑(right i) ≤ 0 at le
    omega
  have hl : ∀ i, i < m → left i < n := fun i h => Nat.lt_trans (distinct i h) (hr i h)
  let g : Matching.Graph := ⟨n,m,left,right,distinct,hr⟩
  refine ⟨hl,hr,?_⟩
  rw [layout]
  obtain ⟨init,all⟩ := pricedCover g submittedPrice (pricing g).property
  obtain ⟨r,path,_⟩ := witness all
  refine ⟨initial,init,all.1,⟨r,path⟩,?_⟩
  intro z hz
  obtain ⟨s,ans,binary,cover,ratio⟩ := all.2 z hz
  refine ⟨s,ans,⟨fun i h => ⟨Nat.zero_le _,binary i h⟩,?_⟩,?_⟩
  · apply (maxNonpos _ _).mpr
    intro i hi
    have good : 1 ≤ s (left i) + s (right i) := cover i hi
    change (1 : Int) - ↑(s (left i) + s (right i)) ≤ 0
    omega
  · intro y feasible
    have good : Matching.covers g y := by
      intro i hi
      change 1 ≤ y (left i) + y (right i)
      have coverY := (maxNonpos _ _).mp feasible.2 i hi
      change (1 : Int) - ↑(y (left i) + y (right i)) ≤ 0 at coverY
      omega
    have h : sumN n s ≤ 2 * sumN n y := ratio y good
    refine ⟨Int.ofNat_nonneg _,?_⟩
    change (1 : Int) * ↑(sumN n s) ≤ 2 * ↑(sumN n y)
    omega

end ORProof.CoverStack

run_cmd ORProof.audit `ORProof.CoverStack.translation
run_cmd ORProof.audit `ORProof.CoverStack.layout
run_cmd ORProof.audit `ORProof.CoverStack.checked
run_cmd ORProof.audit `ORProof.CoverStack.choiceCost
run_cmd ORProof.audit `ORProof.CoverStack.sourceRatio
