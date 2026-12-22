namespace ORProof.ScheduleStack
open StackMachine Segment Indexed

def code := submitted.procs[0]'(by decide)
def program (n : Nat) (v : Vec) : Program :=
  ⟨[[↑n],List.ofFn (fun i : Fin n => (v i.val : Int))],submitted.procs⟩

def blank : Frame := {proc := 0, pc := 0, locals := List.replicate 9 none}
def initial : State := {stack := [blank], account := {calls := [1,0]}}

def atBound (n : Nat) : Frame :=
  {proc := 0, pc := 6, sizes := [(1,2),(0,n)],
   locals := [some (List.replicate n 0),some [0,0],some [0],some [0],none,none,none,none,none]}

def atScan (n : Nat) (v : Vec) : Frame :=
  {atBound n with
    pc := 9
    locals := [some (List.replicate n 0),some [0,0],some [0],some [0],
     some [↑(Allocation.base n v)],some [0],some [0],none,none]}

variable {n : Nat} {v : Vec}

theorem beginRun : start (program n v) = some initial := rfl

theorem prepare (pos : 0 < n) :
    Path (program n v) blank (atBound n) [(0,0),(0,1),(0,3),(0,4),(0,5)] := by
  let p := program n v
  have a := fill (p := p) (f := blank) (proc := code) (bl := code.blocks[0]'(by decide))
    (j := 0) (n := n) ⟨rfl,rfl⟩ rfl (inputRead rfl) (literal 0) (by decide)
  let plan := filled blank 1 0 n 0
  have b := branch (p := p) (f := plan) (proc := code) (bl := code.blocks[1]'(by decide))
    ⟨rfl,rfl⟩ rfl (binaryOp (inputRead (s := 0) (x := ↑n) rfl) (literal 0) .eq)
  have ne : ((n : Int) == 0) = false := by simp; omega
  simp only [binary,ne,bit,Bool.false_eq_true,ite_false] at b
  let initLoad := {plan with pc := 3}
  have c := fill (p := p) (f := initLoad) (proc := code) (bl := code.blocks[3]'(by decide))
    (j := 1) (n := 2) ⟨rfl,rfl⟩ rfl (literal 2) (literal 0) (show 1 < 9 by decide)
  let load := filled initLoad 4 1 2 0
  have d := zero (p := p) (f := load) (proc := code) (bl := code.blocks[4]'(by decide))
    (j := 2) ⟨rfl,rfl⟩ rfl (show 2 < 9 by decide)
  let index := {load with pc := 5, locals := load.locals.set 2 (some [0])}
  have e := zero (p := p) (f := index) (proc := code) (bl := code.blocks[5]'(by decide))
    (j := 3) ⟨rfl,rfl⟩ rfl (show 3 < 9 by decide)
  exact (((a.thenDo b).thenDo c).thenDo d).thenDo e

theorem compute :
    Path (program n v) (atBound n) (atScan n v) [(0,6),(0,7),(0,8)] := by
  let p := program n v
  have len : Yields p (atBound n) (.load (.input 0)) (↑n) := inputRead rfl
  have items : Items p (atBound n) (.index (.input 1) (.localVar 0)) n v :=
    fun _ hi => readEach hi rfl
  have bound := binaryOp (peakZero len items) (ceiling (y := 2) (total len items)
    (literal 2) (by decide)) .max
  have eq : binary .max (peak n v) (↑((sumN n v+2-1)/2 : Nat)) = ↑(Allocation.base n v) := by
    simp only [binary,Allocation.base]
    omega
  rw [eq] at bound
  have write := temp (p := p) (proc := code) (bl := code.blocks[6]'(by decide))
    (j := 4) ⟨rfl,rfl⟩ rfl bound (show 4 < 9 by decide)
  let saved := {atBound n with pc := 7, locals := (atBound n).locals.set 4 (some [↑(Allocation.base n v)])}
  have first := zero (p := p) (f := saved) (proc := code) (bl := code.blocks[7]'(by decide))
    (j := 5) ⟨rfl,rfl⟩ rfl (show 5 < 9 by decide)
  let head := {saved with pc := 8, locals := saved.locals.set 5 (some [0])}
  have index := zero (p := p) (f := head) (proc := code) (bl := code.blocks[8]'(by decide))
    (j := 6) ⟨rfl,rfl⟩ rfl (show 6 < 9 by decide)
  exact (write.thenDo first).thenDo index

theorem entered (pos : 0 < n) :
    ∃ s t es, start (program n v) = some s ∧ Runs (program n v) s es t ∧
      t.stack = [atScan n v] ∧ Valid (program n v) t ∧
      es.map (fun e => (e.proc,e.pc)) = [(0,0),(0,1),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8)] := by
  have ok : Valid (program n v) initial := ⟨by decide,rfl⟩
  obtain ⟨t,es,steps,stack,valid,sites⟩ :=
    ((prepare pos).thenDo compute) initial [] rfl ok
  exact ⟨_,_,_,beginRun,steps,stack,valid,sites⟩

theorem empty (v : Vec) :
    ∃ t es, Runs (program 0 v) initial es t ∧ t.stack = [] ∧ t.answer = some [[]] := by
  refine ⟨_,_,.cons (by rfl) (.cons (by rfl) (.cons (by rfl) (.nil _))),rfl,rfl⟩

def frame (n : Nat) (v : Vec) (x : Allocation.Cursor) (pc : Nat)
    (loops : List (Nat × Int)) : Frame :=
  {atScan n v with
    pc, loops
    locals := [some (List.replicate n 0),some [0,0],some [0],some [0],
      some [↑(Allocation.base n v)],some [↑x.first],some [↑x.k],none,none]}

def head (n : Nat) (v : Vec) (x : Allocation.Cursor) (f : Frame) : Prop :=
  f = frame n v x 9 [] ∨ ∃ r, f = frame n v x 9 [(9,r)] ∧ (n : Int) - x.k < r

def place (n : Nat) (v : Vec) (j : Nat) := frame n v ⟨j,n⟩ 13 []

theorem testHead {x : Allocation.Cursor} {f : Frame} (h : head n v x f) (le : x.k ≤ n) :
    Path (program n v) f
      (if x.k < n then frame n v x 10 [(9,(n : Int)-x.k)] else frame n v x 13 []) [(0,9)] := by
  have step (rs : List (Nat × Int))
      (drop : ∀ r, rs.lookup 9 = some r → (n : Int) - x.k < r) :
      Path (program n v) (frame n v x 9 rs)
        (setRank (frame n v x 9 rs) (↑n - ↑x.k) (decide (x.k < n)) (code.blocks[9]'(by decide)))
        [(0,9)] := by
    refine loopTest (proc := code) ⟨rfl,rfl⟩ (by rfl) ?_ ?_ ?_ (by omega) drop
    · intro term ht
      simp only [List.mem_singleton] at ht
      subst term
      rw [show (1 : Int) = binary .le x.k n by simp [binary,bit,le]]
      exact binaryOp (localRead rfl) (inputRead rfl) .le
    · exact binaryOp (inputRead rfl) (localRead rfl) .sub
    · rw [show bit (x.k < n) = binary .lt x.k n by simp [binary,bit]]
      exact binaryOp (localRead rfl) (inputRead rfl) .lt
  rcases h with rfl|⟨r,rfl,lt⟩
  · have move := step [] (by simp)
    split <;> rename_i h <;> simp only [h,decide_true,decide_false] at move <;> exact move
  · have move := step [(9,r)] (by simp [lt])
    split <;> rename_i h <;> simp only [h,decide_true,decide_false] at move <;> exact move

theorem iterateScan (x : Allocation.Cursor) (u : Frame) (h : head n v x u)
    (safe : (Allocation.scan n v).safe x) (guard : (Allocation.scan n v).guard x) :
    ∃ a g sites, (Allocation.scan n v).allowed x a ∧ Path (program n v) u g sites ∧
      head n v ((Allocation.scan n v).step x a) g := by
  change x.k < n at guard
  have enter := testHead h safe
  rw [if_pos guard] at enter
  let rs : List (Nat × Int) := [(9,(n : Int)-x.k)]
  let f := frame n v x 10 rs
  have item : Yields (program n v) f (.index (.input 1) (.load (.slot 6))) (↑(v x.k)) := by
    apply observed (j := x.k) (v := List.ofFn (fun j : Fin n => (v j.val : Int))) (localRead rfl) rfl
    simp [guard]
  have compare := branch (proc := code) (bl := code.blocks[10]'(by decide)) ⟨rfl,rfl⟩ rfl
    (binaryOp (binaryOp (literal 2) (localRead (s := 4) (x := ↑(Allocation.base n v)) rfl) .mul)
      (binaryOp (literal 3) item .mul) .lt)
  by_cases heavy : 2 * Allocation.base n v < 3 * v x.k
  · have yes : (2 : Int) * ↑(Allocation.base n v) < 3 * ↑(v x.k) := by omega
    simp [binary,bit,yes] at compare
    have save : Path (program n v) (frame n v x 11 rs) (frame n v ⟨x.k,n⟩ 9 rs) [(0,11)] := by
      apply single (proc := code) (bl := code.blocks[11]'(by decide)) ⟨rfl,rfl⟩
      intro s rest
      exact ⟨_,rfl,rfl,rfl⟩
    refine ⟨(),_,_,trivial,(enter.thenDo compare).thenDo save,?_⟩
    simp only [Allocation.scan,if_pos heavy]
    exact .inr ⟨_,rfl,by change (n : Int) - n < ↑n - ↑x.k; omega⟩
  · have no : ¬ (2 : Int) * ↑(Allocation.base n v) < 3 * ↑(v x.k) := by omega
    simp [binary,bit,no] at compare
    have inc : Path (program n v) (frame n v x 12 rs)
        (frame n v ⟨x.first,x.k+1⟩ 9 rs) [(0,12)] := by
      apply single (proc := code) (bl := code.blocks[12]'(by decide)) ⟨rfl,rfl⟩
      intro s rest
      exact ⟨_,rfl,rfl,rfl⟩
    refine ⟨(),_,_,trivial,(enter.thenDo compare).thenDo inc,?_⟩
    simp only [Allocation.scan,if_neg heavy]
    exact .inr ⟨_,rfl,by change (n : Int) - ↑(x.k+1) < ↑n - ↑x.k; omega⟩

theorem selected (pos : 0 < n) :
    ∃ j g sites, Path (program n v) (atScan n v) g sites ∧ g = place n v j ∧
      Allocation.selected n v j := by
  have ok := Allocation.scanSound (p := v) pos (Allocation.selected n v) (fun _ h => h)
  refine simulate (head n v) (fun j g => g = place n v j) iterateScan ?_ ok (.inl rfl)
  intro x u h le stop
  change x.k ≤ n at le
  change ¬ x.k < n at stop
  have exit := testHead h le
  rw [if_neg stop] at exit
  refine ⟨_,_,exit,?_⟩
  have eq : x.k = n := by omega
  simp only [place,Allocation.scan,← eq]

/-- This stops at the allocation loop. No assignment or bound on the final
    makespan is inferred from the prefix alone. -/
theorem selectionFromStart (pos : 0 < n) :
    ∃ s t es j, start (program n v) = some s ∧ Runs (program n v) s es t ∧
      t.stack = [place n v j] ∧ Valid (program n v) t ∧ Allocation.selected n v j := by
  obtain ⟨s,u,es,init,setup,stack,ok,_⟩ := entered (v := v) pos
  obtain ⟨j,g,sites,path,rfl,hj⟩ := selected (v := v) pos
  obtain ⟨t,ts,steps,out,valid,_⟩ := path u [] stack ok
  exact ⟨s,t,es++ts,j,init,Segment.append setup steps,out,valid,hj⟩

end ORProof.ScheduleStack

run_cmd ORProof.audit `ORProof.ScheduleStack.beginRun
run_cmd ORProof.audit `ORProof.ScheduleStack.prepare
run_cmd ORProof.audit `ORProof.ScheduleStack.compute
run_cmd ORProof.audit `ORProof.ScheduleStack.entered
run_cmd ORProof.audit `ORProof.ScheduleStack.empty
run_cmd ORProof.audit `ORProof.ScheduleStack.testHead
run_cmd ORProof.audit `ORProof.ScheduleStack.iterateScan
run_cmd ORProof.audit `ORProof.ScheduleStack.selected
run_cmd ORProof.audit `ORProof.ScheduleStack.selectionFromStart
