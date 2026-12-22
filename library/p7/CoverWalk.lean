namespace ORProof.CoverStack
open StackMachine StackPaths Segment Indexed AllActions Meter
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

variable (g : Matching.Graph) (score : Term) {b : Bill}

/-- From the head of the loop through the return. k counts choices and q
    counts successful guard tests across all menus on this path. -/
def suffixCost (b : Bill) (k q : Nat) : Counts :=
  ⟨3*k+2,(k+1)*(headCost g).reads + k*(5+6*g.m) + q*b.reads + 1,3*k,
    (k+1)*(headCost g).comparisons + k*g.m + q*b.comparisons + (q-k),2*k⟩

theorem addRound (base : Counts) (b : Bill) (k q a : Nat) (lo : 1 ≤ a) (live : k ≤ q) :
    ((((base.plus (headCost g)).plus (menuFee g.m a ⟨1,0⟩ ⟨6,1⟩ b)).plus
      ⟨1,4,2,0,2⟩).plus (suffixCost g b k q)) =
    base.plus (suffixCost g b (1+k) (a+q)) := by
  apply countsEq <;>
    simp only [Counts.plus,suffixCost,headCost,menuFee,Nat.add_mul,Nat.one_mul,Nat.mul_one,
      Nat.mul_comm g.m 6] <;> omega

theorem walkCost (price : Priced g score b) (x : Vec) (f : Frame)
    (ready : Ready g x f) {depth : Nat}
    (bound : Loop.Within (Matching.machine g) (Matching.guarantee g) depth x)
    {s : State} (st : s.stack = [f]) (ok : Valid (program g uncovered score) s)
    {r : StackPaths.Path} (walk : Walk (program g uncovered score) true s r) :
    let k := rounds r.events
    let q := candidates r.events
    Matching.count g x + 2*k ≤ g.n ∧ k ≤ q ∧ q ≤ k*g.m ∧ r.events.length = 3*k+2 ∧
      r.account.total = s.account.total.plus (suffixCost g b k q) := by
  induction depth generalizing x f s r with
  | zero => exact False.elim bound
  | succ depth ih =>
    rw [Loop.Within] at bound
    obtain ⟨a,h,rfl,old⟩ := ready
    have le : Matching.count g x ≤ g.n := bound.1.2
    have test := paidHead g score x a h old le
    by_cases go : (Matching.machine g).guard x
    · rw [if_pos ((active g x).mpr go)] at test
      obtain ⟨t,rt,st1,ok1,c1,w1,e1,rfl⟩ := Meter.advance ⟨rfl,rfl⟩ test st ok walk
      have rules := fullScan g score price x a
      obtain ⟨i,pick,u,ru,hi,free,_,lo,top,st2,ok2,c2,w2,e2,rfl⟩ :=
        Meter.select (proc := code uncovered score)
          (bl := ⟨.choose 1 edges uncovered score false,4,0⟩)
          ⟨rfl,rfl⟩ rfl rules ((Matching.enabled g x).mp go) st1 ok1 w1
      have put := paidWrite g score x i [(2,rank g x)] hi
      obtain ⟨v,rv,st3,ok3,c3,w3,e3,rfl⟩ := Meter.advance ⟨rfl,rfl⟩ put st2 ok2 w2
      have delta := Matching.costStep g x i hi free
      have next : Ready g (Matching.add g x i) (frame g (Matching.add g x i) i 2 [(2,rank g x)]) := by
        refine ⟨i,_,rfl,.inr ⟨_,rfl,?_⟩⟩
        unfold rank
        omega
      obtain ⟨small,live,cap,len,bill⟩ := ih _ _ next ((bound.2.1 go).2 i ⟨hi,free⟩) st3 ok3 w3
      simp only [StackPaths.Path.prepend,rounds,candidates,Option.isSome,Bool.false_eq_true,↓reduceIte,
        Nat.zero_add,List.length_cons]
      refine ⟨by omega,by omega,?_,by omega,?_⟩
      · rw [Nat.add_mul,Nat.one_mul]; omega
      · rw [bill,c3,c2,c1]
        exact addRound g _ b _ _ _ lo live
    · rw [if_neg (fun h => go ((active g x).mp h))] at test
      obtain ⟨t,rt,st1,ok1,c1,w1,e1,rfl⟩ := Meter.advance ⟨rfl,rfl⟩ test st ok walk
      obtain ⟨ev,tail,c2⟩ := Meter.finish (proc := code uncovered score)
        (bl := ⟨.finish [selected],0,0⟩) (ys := [cells g.n x]) (fee := ⟨1,1,0,0,0⟩)
        ⟨rfl,rfl⟩ (fun _ => ⟨_,rfl,rfl⟩) st1 ok1 w1
      simp only [StackPaths.Path.prepend,tail,rounds,candidates,Option.isSome,Bool.false_eq_true,↓reduceIte,Nat.zero_add]
      refine ⟨le,Nat.le_refl _,Nat.zero_le _,rfl,?_⟩
      rw [c2,c1]
      apply countsEq <;> simp [Counts.plus,suffixCost,headCost,Nat.add_assoc]

def wholeCost (b : Bill) (k q : Nat) : Counts :=
  ⟨3*k+4,2+(k+1)*(5+2*g.n+4*g.m)+k*(5+6*g.m)+q*b.reads,g.n+1+3*k,
    (k+1)*(2+(g.m-1))+k*g.m+q*b.comparisons+(q-k),2*k⟩

theorem measuredCover (price : Priced g score b) {r : StackPaths.Path}
    (walk : Walk (program g uncovered score) true initial r) :
    let k := rounds r.events
    let q := candidates r.events
    2*k ≤ g.n ∧ k ≤ q ∧ q ≤ k*g.m ∧ r.events.length = 3*k+4 ∧
      r.account.total = wholeCost g b k q := by
  obtain ⟨t,rt,st1,ok1,c1,w1,e1,rfl⟩ := Meter.advance ⟨rfl,rfl⟩ (paidInit g score) rfl
    ⟨show 3 < 6 by decide,rfl⟩ walk
  obtain ⟨u,ru,st2,ok2,c2,w2,e2,rfl⟩ := Meter.advance ⟨rfl,rfl⟩ (paidSeed g score) st1 ok1 w1
  obtain ⟨small,live,cap,len,bill⟩ := walkCost g score price _ _ ⟨0,[],rfl,.inl rfl⟩
    (Matching.allChoices g) st2 ok2 w2
  simp only [StackPaths.Path.prepend,rounds,candidates,Option.isSome,Bool.false_eq_true,↓reduceIte,
    Nat.zero_add,List.length_cons]
  refine ⟨by omega,live,cap,by omega,?_⟩
  rw [bill,c2,c1]
  apply countsEq <;> simp only [initial,Counts.plus,wholeCost,suffixCost,headCost] <;> omega

theorem countEvents (es : List Mark) :
    rounds es = (es.filter (fun e => e.pick.isSome)).length ∧
    candidates es = (es.map fun e => (e.pick.map fun q => q.allowed.length).getD 0).sum := by
  induction es with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    cases h : e.pick <;> simp [rounds,candidates,List.filter_cons,h,ih.1,ih.2,Nat.add_comm]

end ORProof.CoverStack
run_cmd ORProof.audit `ORProof.CoverStack.addRound
run_cmd ORProof.audit `ORProof.CoverStack.walkCost
run_cmd ORProof.audit `ORProof.CoverStack.measuredCover
run_cmd ORProof.audit `ORProof.CoverStack.countEvents
