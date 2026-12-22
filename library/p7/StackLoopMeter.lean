/- Include the invariant, decreasing expression and guard on every visit,
   including the final loop test. The maximum uses no default on nonempty data. -/
namespace ORProof.Meter
open StackMachine Segment AllActions

variable {p : Program} {f : Frame} {x : Int} {a b : Term} {l r : Bill}

theorem chargedValue (ok : Yields p f a x) (bill : Rated (value p f a) l) :
    Measured (value p f a) x l := by
  obtain ⟨y,rate⟩ := bill
  intro w
  obtain ⟨u,h,_,_⟩ := ok w
  obtain ⟨v,e,rd,cmp⟩ := rate w
  rw [h] at e
  cases e
  exact ⟨_,h,rd,cmp⟩

theorem ratedMaxFold (act : Nat → Eval Int) (n : Nat) (first : Int)
    (body : ∀ i, i < n → Rated (act i) r) :
    Rated ((List.range n).foldlM (fun s i => do return max s (← act i)) first)
      ⟨n*r.reads,n*r.comparisons⟩ := by
  induction n with
  | zero => exact ⟨first,fun w => ⟨w,rfl,by simp,by simp⟩⟩
  | succ n ih =>
    obtain ⟨x,c⟩ := ih (fun i h => body i (by omega))
    obtain ⟨y,b⟩ := body n (by omega)
    refine ⟨max x y,?_⟩
    intro w
    obtain ⟨u,e,er,ec⟩ := c w
    obtain ⟨v,h,hr,hc⟩ := b u
    refine ⟨v,?_,by simp [hr,er,Nat.succ_mul,Nat.add_assoc],by simp [hc,ec,Nat.succ_mul,Nat.add_assoc]⟩
    simp only [bind,StateT.bind,pure,StateT.pure] at e
    simp [List.range_succ,List.foldlM_append,bind,StateT.bind,e,h,pure,StateT.pure]

theorem ratedPeak {n : Nat} {env : List Int}
    (length : Measured (evalTerm p f none env a) (↑n) l)
    (body : ∀ i, i < n → Rated (evalTerm p f none (↑i::env) b) r) :
    Rated (evalTerm p f none env (.maximum a b (.num 0)))
      ⟨l.reads+n*r.reads,l.comparisons+(n-1)+n*r.comparisons⟩ := by
  cases n with
  | zero =>
    refine ⟨0,?_⟩
    intro w
    obtain ⟨u,h,rd,cmp⟩ := length w
    exact ⟨u,by simp [evalTerm,bind,StateT.bind,h,guard,pure,StateT.pure],by simpa using rd,by simpa using cmp⟩
  | succ n =>
    obtain ⟨x,first⟩ := body 0 (by omega)
    obtain ⟨y,c⟩ := ratedMaxFold (r := r) (fun i => evalTerm p f none ((↑i+1)::env) b) n x
      (fun i hi => by simpa using body (i+1) (by omega))
    refine ⟨y,?_⟩
    intro w
    obtain ⟨u,h,rd,cmp⟩ := length w
    let t := {u with counts := {u.counts with comparisons := u.counts.comparisons + n}}
    obtain ⟨v,head,vr,vc⟩ := first t
    obtain ⟨z,tail,zr,zc⟩ := c v
    refine ⟨z,?_,?_,?_⟩
    · simp only [evalTerm,bind,StateT.bind,h,Option.bind,guard,Int.ofNat_nonneg,
        ↓reduceIte,pure,StateT.pure]
      change ((evalTerm p f none (↑(0:Nat)::env) b t).bind _) = _
      rw [head]
      exact tail
    · simp only [zr,vr,t,rd,Nat.succ_mul]; omega
    · simp only [zc,vc,t,cmp,Nat.succ_mul]; omega

def loopCost (i r t : Bill) : Counts :=
  ⟨1,i.reads+r.reads+t.reads,0,i.comparisons+r.comparisons+t.comparisons,0⟩

theorem loop {proc : Proc} {bl : Block} {test inv rank : Term} {take : Bool}
    {ic rc tc : Bill}
    (inst : bl.instr = .loop test [inv] rank)
    (holds : Measured (value p f inv) 1 ic) (measure : Measured (value p f rank) x rc)
    (cond : Measured (value p f test) (bit take) tc) (lo : 0 ≤ x)
    (drops : ∀ old, f.loops.lookup f.pc = some old → x < old) :
    Effect p f (setRank f x take bl) proc bl (loopCost ic rc tc) := by
  intro s
  obtain ⟨u,check,rd,cmp⟩ := holds (startWork f [])
  obtain ⟨v,h,vr,vc⟩ := measure u
  obtain ⟨z,e,zr,zc⟩ := cond v
  obtain ⟨us,uw,ui⟩ := expression p f none [] inv _ _ _ check
  obtain ⟨vs,vw,vi⟩ := expression p f none [] rank _ _ _ h
  obtain ⟨zs,zw,zi⟩ := expression p f none [] test _ _ _ e
  have bill : z.counts = loopCost ic rc tc := by
    apply countsEq <;> simp [loopCost,zs,zw,zi,vs,vw,vi,us,uw,ui,zr,zc,vr,vc,rd,cmp,startWork,Nat.add_assoc]
  have valid : validate p f [inv] (result := none) (startWork f []) = some ((),u) := by
    unfold value at check
    simp [validate,List.forM_cons,bind,StateT.bind,check,guard,pure,StateT.pure]
  refine ⟨back s (setRank f x take bl) [],{z with event := {z.event with rank := some x,taken := some take}},
    ?_,rfl,rfl,rfl,bill⟩
  cases past : f.loops.lookup f.pc with
  | none => cases take <;> simp [perform,inst,bind,StateT.bind,valid,h,past,guard,lo,e,pure,StateT.pure,bit,setRank] <;> rfl
  | some old =>
    have lt := drops old past
    cases take <;> simp [perform,inst,bind,StateT.bind,valid,h,past,guard,lo,lt,e,pure,StateT.pure,bit,setRank] <;> rfl

end ORProof.Meter
run_cmd ORProof.audit `ORProof.Meter.chargedValue
run_cmd ORProof.audit `ORProof.Meter.ratedMaxFold
run_cmd ORProof.audit `ORProof.Meter.ratedPeak
run_cmd ORProof.audit `ORProof.Meter.loop
