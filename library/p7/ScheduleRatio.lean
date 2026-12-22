namespace ORProof.ScheduleStack
open StackMachine Indexed

theorem translation : submitted = encoded := rfl

theorem checked : StackPaths.Certified submitted false observed := by
  rw [translation]
  exact StackPaths.certified (by decide +kernel)

def objective (n : Nat) (p m : Vec) : Int :=
  max (↑(sumN n (fun i => p i * m i)))
    (FamilySource.sumI n (fun i => (p i : Int) * (1 - (m i : Int))))

theorem costEq {n : Nat} (p m : Vec) (bound : Allocation.binary n m) :
    objective n p m = ↑(Allocation.cost n p m) := by
  have same : ∀ i, i < n → (p i : Int) * (1 - (m i : Int)) = ↑(p i * (1 - m i)) := by
    intro i hi
    have := bound i hi
    rw [Int.natCast_mul, Int.ofNat_sub (by omega : m i ≤ 1)]
    rfl
  unfold objective Allocation.cost
  rw [FamilySource.castSum same]
  omega

theorem sourceRatio : typedGoal := by
  intro n p
  obtain ⟨lower,s,init,tree,live,all⟩ := guarantee n p
  refine ⟨s,init,tree,live,?_⟩
  intro r path
  obtain ⟨m,answer,binary,ratio,_⟩ := all r path
  refine ⟨m,answer,fun i hi => ⟨Nat.zero_le _,Nat.le_of_lt_succ (binary i hi)⟩,
    Int.ofNat_nonneg _,?_,?_⟩
  · intro y hy
    have valid : Allocation.binary n y := fun i hi => Nat.lt_succ_of_le (hy i hi).2
    change 0 ≤ objective n p y ∧ (Allocation.base n p : Int) ≤ objective n p y
    rw [costEq p y valid]
    exact ⟨Int.ofNat_nonneg _,Int.ofNat_le.mpr (lower y valid)⟩
  · change 3 * objective n p m ≤ 4 * (Allocation.base n p : Int)
    rw [costEq p m binary]
    omega

end ORProof.ScheduleStack

run_cmd ORProof.audit `ORProof.Allocation.reference
run_cmd ORProof.audit `ORProof.Allocation.scanSound
run_cmd ORProof.audit `ORProof.Allocation.packSound
run_cmd ORProof.audit `ORProof.Allocation.advance
run_cmd ORProof.audit `ORProof.Allocation.capacity
run_cmd ORProof.audit `ORProof.Allocation.monotone
run_cmd ORProof.audit `ORProof.Allocation.carried
run_cmd ORProof.audit `ORProof.Allocation.remaining
run_cmd ORProof.audit `ORProof.Allocation.finish
run_cmd ORProof.audit `ORProof.Allocation.record
run_cmd ORProof.audit `ORProof.Allocation.advanceLedger
run_cmd ORProof.audit `ORProof.Indexed.frontLt
run_cmd ORProof.audit `ORProof.Indexed.positionFront
run_cmd ORProof.audit `ORProof.Indexed.frontPosition
run_cmd ORProof.audit `ORProof.ScheduleStack.translation
run_cmd ORProof.audit `ORProof.ScheduleStack.checked
run_cmd ORProof.audit `ORProof.ScheduleStack.costEq
run_cmd ORProof.audit `ORProof.ScheduleStack.sourceRatio
