-- The test harness supplies submitted, encoded and observed as data.
namespace ORProof.RollingStep
open StackMachine
def emitted := submitted.procs
def entry := emitted.get ⟨0,by decide⟩

theorem dispatch : Layout emitted entry := ⟨rfl,rfl,rfl,rfl,rfl⟩
theorem caller : CallSite emitted entry := ⟨rfl,rfl,by decide,rfl⟩
theorem loop : LoopCode emitted entry := ⟨dispatch,caller,rfl,rfl⟩


theorem blocks : TableCode emitted entry := ⟨loop,rfl,rfl,rfl⟩
theorem initCode : StartCode emitted entry := ⟨blocks,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem backCode : BackCode emitted entry := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem actual : Code emitted entry := ⟨initCode,backCode⟩

def inputs (w : Weights) (v : Rewards) (n W : Nat) : List Cell :=
  [[(W : Int)],[(n : Int)],List.ofFn (fun j : Fin n => v j),List.ofFn (fun j : Fin n => (w j : Int))]

def program (w : Weights) (v : Rewards) (n W : Nat) : Program := ⟨inputs w v n W,emitted⟩

variable (w : Weights) (v : Rewards) (n W : Nat)

theorem data : Instance (program w v n W) w v n W := by
  refine ⟨⟨⟨List.ofFn (fun j : Fin n => (w j : Int)),rfl,?_⟩,
    ⟨List.ofFn (fun j : Fin n => v j),rfl,?_⟩⟩,rfl,rfl⟩ <;>
    intro j hj <;> simp [List.getElem?_ofFn,hj]

/-- For every valid input the exported procedure list has a unique accepted
    report, whose answer is globally optimal in the original binary domain. -/
theorem verified :
    ∃ r : Report, check (program w v n W) r = true ∧ Optimal w v n W r ∧
      ∀ s : Report, check (program w v n W) s = true → r = s := by
  obtain ⟨r,ok,best⟩ := solves (p := program w v n W) actual (data w v n W)
  exact ⟨r,ok,best,fun _ checked => uniqueChecked ok checked⟩

/- The instance below is tied to the same procedure list and a separate
   raw input. Reduction fails on a mismatch of length, order or sign. -/
def supplied (s i : Nat) : Int := (submitted.inputs.getD s []).getD i 0
def weights (i : Nat) := (supplied 3 i).toNat
def profits (i : Nat) := supplied 2 i
def itemCount := (supplied 1 0).toNat
def capacity := (supplied 0 0).toNat

theorem translation : submitted = encoded := rfl
theorem instanceBinding : submitted = program weights profits itemCount capacity := rfl
theorem checked : check submitted observed = true := by
  rw [translation]
  first | decide +kernel | fail "ORPROOF_STACK_REJECTED"

theorem measured : Optimal weights profits itemCount capacity observed := by
  apply allReports (p := program weights profits itemCount capacity) actual (data weights profits itemCount capacity)
  rw [← instanceBinding]
  exact checked

/-- State the family contract directly on the decoded procedures. The target
    mentions neither the candidate's program builder nor its Optimal predicate. -/
theorem contract (weight : Nat → Nat) (profit : Nat → Int) (size budget : Nat) :
    let input : List Cell :=
      [[(budget : Int)],[(size : Int)],List.ofFn (fun j : Fin size => profit j),
       List.ofFn (fun j : Fin size => (weight j : Int))]
    let machine : Program := ⟨input,submitted.procs⟩
    ∃ r : Report, check machine r = true ∧
      (∃ x : Nat → Nat, ∃ xs : List Int,
        r.answer = [xs] ∧ xs.length = size ∧ (∀ j, j < size → xs[j]? = some (x j : Int)) ∧
        Knapsack.feasible weight size budget x ∧
        (∀ y, Knapsack.feasible weight size budget y →
          Knapsack.value profit size y ≤ Knapsack.value profit size x) ∧
        size * (5*(budget+1)+4) + 4*size + 10 ≤ r.events.length ∧
        r.events.length ≤ size * (8*(budget+1)+4) + 5*size + 10) ∧
      ∀ s : Report, check machine s = true → r = s :=
  verified weight profit size budget

end ORProof.RollingStep

run_cmd ORProof.audit `ORProof.RollingStep.dispatch
run_cmd ORProof.audit `ORProof.RollingStep.caller
run_cmd ORProof.audit `ORProof.RollingStep.loop
run_cmd ORProof.audit `ORProof.RollingStep.blocks
run_cmd ORProof.audit `ORProof.RollingStep.initCode
run_cmd ORProof.audit `ORProof.RollingStep.backCode
run_cmd ORProof.audit `ORProof.RollingStep.actual
run_cmd ORProof.audit `ORProof.RollingStep.data
run_cmd ORProof.audit `ORProof.RollingStep.verified
run_cmd ORProof.audit `ORProof.RollingStep.translation
run_cmd ORProof.audit `ORProof.RollingStep.instanceBinding
run_cmd ORProof.audit `ORProof.RollingStep.checked
run_cmd ORProof.audit `ORProof.RollingStep.measured
run_cmd ORProof.audit `ORProof.RollingStep.contract
