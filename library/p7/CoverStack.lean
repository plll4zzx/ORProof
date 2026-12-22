namespace ORProof.CoverStack
open StackMachine Segment Indexed AllActions

def cells (n : Nat) (x : Vec) : Cell := List.ofFn (fun i : Fin n => (x i.val : Int))

def vertices := Term.load (.input 1)
def edges := Term.load (.input 0)
def selected := Term.load (.slot 0)
def edge := Term.load (.slot 1)
def endAt (slot : Nat) (i : Term) := Term.index (.input slot) i
def used (i : Term) := Term.bin .add (.index (.slot 0) (endAt 2 i)) (.index (.slot 0) (endAt 3 i))
def uncovered := Term.bin .eq (used edge) (.num 0)
def gap := Term.bin .sub (.num 1) (used (.localVar 0))
def totalTerm := Term.sum vertices (.index (.slot 0) (.localVar 0))
def headBlock : Block :=
  ⟨.loop (.bin .lt (.num 0) (.maximum edges gap (.num 0))) [.bin .le totalTerm vertices]
      (.bin .sub vertices totalTerm),3,5⟩
def writeBlock : Block :=
  ⟨.update [⟨0,some (endAt 2 edge),.num 1⟩,⟨0,some (endAt 3 edge),.num 1⟩],2,0⟩
def code (test score : Term) : Proc :=
  ⟨1,2,[],[],[],false,none,0,[
    ⟨.init 0 true (some vertices) (.num 0),1,0⟩,
    ⟨.init 1 false none (.num 0),2,0⟩,
    headBlock,⟨.choose 1 edges test score false,4,0⟩,writeBlock,⟨.finish [selected],0,0⟩]⟩

variable (g : Matching.Graph) (test score : Term)

def inputs := [[(g.m : Int)],[↑g.n],cells g.m g.left,cells g.m g.right]
def program : Program := ⟨inputs g,[code test score]⟩

def frame (s : Vec) (a pc : Nat) (history : List (Nat × Int)) : Frame :=
  {proc := 0, pc, sizes := [(0,g.n)], loops := history, locals := [some (cells g.n s),some [↑a]]}

def missing (s : Vec) (i : Nat) := (1 : Int) - (↑(s (g.left i)) + ↑(s (g.right i)))
def rank (s : Vec) : Int := ↑g.n - ↑(Matching.count g s)
def Ready (s : Vec) (f : Frame) : Prop :=
  ∃ a history, f = frame g s a 2 history ∧
    (history = [] ∨ ∃ r, history = [(2,r)] ∧ rank g s < r)

private theorem workStep {α : Type} (m : Work → α × Work) (w : Work) :
    (modifyGet m : Eval α) w = some (m w) := rfl

theorem readGap (s : Vec) (a : Nat) (history : List (Nat × Int)) (i : Nat) (hi : i < g.m) :
    Computes (evalTerm (program g test score) (frame g s a 2 history) none [↑i] gap)
      (missing g s i) := by
  have hr := g.valid i hi
  have hl := Nat.lt_trans (g.distinct i hi) hr
  intro w
  simp [gap,used,endAt,evalTerm,readCell,modifyCounts,modify,changeEvent,requireSome,
    program,inputs,frame,cells,hi,hl,hr,binary,guard,bind,StateT.bind,pure,StateT.pure,
    Option.bind,workStep,missing,Keeps]

theorem testHead (s : Vec) (a : Nat) (h : List (Nat × Int))
    (old : h = [] ∨ ∃ r, h = [(2,r)] ∧ rank g s < r) (le : Matching.count g s ≤ g.n) :
    Path (program g test score) (frame g s a 2 h)
      (if 0 < maxWithZeroDefault (missing g s) g.m then frame g s a 3 [(2,rank g s)]
        else frame g s a 5 []) [(0,2)] := by
  let p := program g test score
  let f := frame g s a 2 h
  have n : Yields p f vertices (↑g.n) := inputRead rfl
  have m : Yields p f edges (↑g.m) := inputRead rfl
  have count : Yields p f totalTerm (↑(Matching.count g s)) := by
    apply total n
    intro i hi w
    simp [evalTerm,readCell,modifyCounts,modify,requireSome,f,frame,cells,hi,guard,bind,
      StateT.bind,pure,StateT.pure,Option.bind,workStep,Keeps]
  have pass := signedPeak m (readGap g test score s a h)
  have run : Path p f (setRank f (rank g s)
      (decide (0 < maxWithZeroDefault (missing g s) g.m)) headBlock) [(0,2)] := by
    refine loopTest (proc := code test score) ⟨rfl,rfl⟩ rfl ?_ (binaryOp n count .sub) ?_ ?_ ?_
    · intro t ht
      change t ∈ [Term.bin .le totalTerm vertices] at ht
      simp only [List.mem_singleton] at ht
      subst t
      simpa [binary,bit,le] using binaryOp count n .le
    · exact binaryOp (literal 0) pass .lt
    · unfold rank; omega
    · rcases old with e|⟨r,e,lt⟩ <;> simp [f,frame,e, *]
  have clear : h.filter (fun x => x.1 != 2) = [] := by
    rcases old with e | ⟨r,e,_⟩ <;> simp [e]
  split <;> rename_i active <;>
    simp only [setRank,f,frame,active,decide_true,decide_false,clear] at run ⊢ <;> exact run

theorem active (s : Vec) :
    0 < maxWithZeroDefault (missing g s) g.m ↔ (Matching.machine g).guard s := by
  rw [maxPositive,Matching.enabled]
  change (∃ i, i < g.m ∧ 0 < missing g s i) ↔ ∃ i, i < g.m ∧ Matching.free g s i
  unfold missing Matching.free
  constructor <;> rintro ⟨i,hi,h⟩ <;> exact ⟨i,hi,by omega⟩

end ORProof.CoverStack

run_cmd ORProof.audit `ORProof.CoverStack.readGap
run_cmd ORProof.audit `ORProof.CoverStack.testHead
run_cmd ORProof.audit `ORProof.CoverStack.active

namespace ORProof.CoverStack
open StackMachine Segment Indexed AllActions

variable (g : Matching.Graph) (test score : Term)

def blank : Frame := {proc := 0,pc := 0,locals := [none,none]}
def initial : State := {stack := [blank],account := {calls := [1]}}

theorem prepareStart :
    Path (program g test score) blank (frame g (fun _ => 0) 0 2 []) [(0,0),(0,1)] := by
  let c := code test score
  have a := fill (p := program g test score) (f := blank) (proc := c) (bl := c.blocks[0]'(show 0 < 6 by decide))
    (j := 0) (n := g.n) ⟨rfl,rfl⟩ rfl (inputRead rfl) (literal 0) (by decide)
  have b := zero (p := program g test score) (f := filled blank 1 0 g.n 0)
    (proc := c) (bl := c.blocks[1]'(show 1 < 6 by decide)) (j := 1) ⟨rfl,rfl⟩ rfl (show 1 < 2 by decide)
  have empty : cells g.n (fun _ => 0) = List.replicate g.n 0 := by
    apply List.ext_getElem <;> simp [cells]
  simp only [frame, empty]
  exact a.thenDo b

theorem cellsPut (s : Vec) (i : Nat) (hi : i < g.n) :
    (cells g.n s).set i 1 = cells g.n (Indexed.put s i 1) := by
  apply List.ext_getElem
  · simp [cells]
  intro j h h'
  by_cases eq : i = j
  · subst i; simp [cells,Indexed.put,hi]
  · simp [cells,List.getElem_set,eq,Indexed.put,Ne.symm eq]

theorem write (s : Vec) (i : Nat) (h : List (Nat × Int)) (hi : i < g.m) :
    Path (program g test score) (frame g s i 4 h)
      (frame g (Matching.add g s i) i 2 h) [(0,4)] := by
  apply single (proc := code test score) (bl := writeBlock) ⟨rfl,rfl⟩
  intro st rest
  have hr := g.valid i hi
  have hl := Nat.lt_trans (g.distinct i hi) hr
  have readL : (program g test score).inputs[2]? = some (cells g.m g.left) := rfl
  have readR : (program g test score).inputs[3]? = some (cells g.m g.right) := rfl
  have l : (cells g.m g.left)[i]? = some (↑(g.left i)) := by simp [cells,hi]
  have r : (cells g.m g.right)[i]? = some (↑(g.right i)) := by simp [cells,hi]
  have roomL : g.left i < (cells g.n s).length := by simpa [cells] using hl
  have roomR : g.right i < (cells g.n s).length := by simpa [cells] using hr
  simp only [frame,Matching.add,← cellsPut g _ _ hr,← cellsPut g _ _ hl]
  simp [perform,writeBlock,endAt,edge,StackMachine.prepare,commit,StackMachine.put,
    List.mapM_cons,List.foldlM_cons,value,evalTerm,readCell,modifyCounts,changeEvent,modify,
    guard,bind,StateT.bind,pure,StateT.pure,Option.bind,requireSome,Option.mapM,workStep,
    readL,readR,l,r,roomL,roomR,back,startWork,Nat.ne_of_lt (g.distinct i hi)]

def result (ys : List Cell) := ∃ s, ys = [cells g.n s] ∧ Matching.guarantee g s

/-- Local eligibility may be tightened, provided some free edge survives
    at each live state. The ranking may be any defined expression. -/
def Selection : Prop :=
  ∀ s a, (Matching.machine g).safe s → (Matching.machine g).guard s →
    ∃ legal l c r,
      Scan (program g test score) (frame g s a 3 [(2,rank g s)]) 1 edges test score g.m legal l c r ∧
      (∃ i, i < g.m ∧ legal i) ∧ (∀ i, i < g.m → legal i → Matching.free g s i)

theorem takeStep (rules : Selection g test score)
    (s : Vec) (f : Frame) (h : Ready g s f)
    (safe : (Matching.machine g).safe s) (live : (Matching.machine g).guard s)
    (next : ∀ i, (Matching.machine g).allowed s i → ∀ u,
      Ready g ((Matching.machine g).step s i) u →
      From (program g test score) u (result g)) : From (program g test score) f (result g) := by
  obtain ⟨a,h,rfl,old⟩ := h
  have go := testHead g test score s a h old safe.2
  rw [if_pos ((active g s).mpr live)] at go
  obtain ⟨legal,l,c,r,check,has,subset⟩ := rules s a safe live
  apply via go
  refine restrictChoice (proc := code test score) (bl := ⟨.choose 1 edges test score false,4,0⟩)
    (allowed := (Matching.machine g).allowed s) ⟨rfl,rfl⟩ rfl check has
    (fun i hi ok => ⟨hi,subset i hi ok⟩) ?_
  intro i ok
  apply via (write g test score s i [(2,rank g s)] ok.1)
  apply next i ok
  refine ⟨i,_,rfl,.inr ⟨_,rfl,?_⟩⟩
  have delta := Matching.costStep g s i ok.1 ok.2
  change rank g (Matching.add g s i) < rank g s
  unfold rank
  omega

theorem leaveLoop (s : Vec) (f : Frame) (h : Ready g s f)
    (safe : (Matching.machine g).safe s) (exit : ¬ (Matching.machine g).guard s)
    (good : Matching.guarantee g ((Matching.machine g).answer s)) :
    From (program g test score) f (result g) := by
  obtain ⟨a,h,rfl,old⟩ := h
  have go := testHead g test score s a h old safe.2
  rw [if_neg (fun e => exit ((active g s).mp e))] at go
  apply via go
  exact finish (proc := code test score) (bl := ⟨.finish [selected],0,0⟩)
    (ys := [cells g.n s]) ⟨rfl,rfl⟩ (fun _ => ⟨_,rfl⟩) ⟨s,rfl,good⟩

theorem solves (rules : Selection g test score) :
    start (program g test score) = some initial ∧ Total (program g test score) initial (result g) := by
  refine ⟨rfl,?_⟩
  have init : Ready g (fun _ => 0) (frame g (fun _ => 0) 0 2 []) := ⟨0,[],rfl,.inl rfl⟩
  have solved := simulateAll (Ready g) (takeStep g test score rules) (leaveLoop g test score)
    (Matching.allChoices g) init
  exact via (prepareStart g test score) solved initial rfl ⟨show 3 < 6 by decide, rfl⟩

end ORProof.CoverStack

run_cmd ORProof.audit `ORProof.CoverStack.prepareStart
run_cmd ORProof.audit `ORProof.CoverStack.cellsPut
run_cmd ORProof.audit `ORProof.CoverStack.write
run_cmd ORProof.audit `ORProof.CoverStack.takeStep
run_cmd ORProof.audit `ORProof.CoverStack.leaveLoop
run_cmd ORProof.audit `ORProof.CoverStack.solves

namespace ORProof.CoverStack
open StackMachine Segment Indexed AllActions

variable (g : Matching.Graph) (score : Term)

def point (s : Vec) (a : Nat) := frame g s a 3 [(2,rank g s)]

/-- Only definedness and work on eligible edges are needed. Prices need
    not be injective, nonnegative, linear or independent of the state. -/
def Priced (bill : Bill) := ∀ s a i, i < g.m → Matching.free g s i →
    ∃ x, Measured (value (program g uncovered score) (trial (point g s a) 1 i) score) x bill

theorem fullScan {bill : Bill} (price : Priced g score bill) (s : Vec) (a : Nat) :
    Scan (program g uncovered score) (point g s a) 1 edges uncovered score g.m
      (Matching.free g s) ⟨1,0⟩ ⟨6,1⟩ bill := by
  refine ⟨show 1 < 2 by decide,?_,?_,price s a⟩
  · intro w
    exact ⟨_,rfl,rfl,rfl⟩
  intro i hi
  have hr := g.valid i hi
  have hl := Nat.lt_trans (g.distinct i hi) hr
  refine ⟨bit ((↑(s (g.left i)) + ↑(s (g.right i)) : Int) == 0),?_,?_⟩
  · intro w
    simp [uncovered,used,endAt,edge,value,evalTerm,trial,point,frame,program,inputs,cells,
      hi,hl,hr,binary,readCell,requireSome,modifyCounts,changeEvent,modify,guard,
      bind,StateT.bind,pure,StateT.pure,Option.bind,workStep]
  · simp [bit,Matching.free]; omega

theorem fullWork {bill : Bill} (price : Priced g score bill) (s : Vec) (a : Nat) :
    let f := point g s a
    ∃ m w, StackPaths.menu (program g uncovered score) f 1 edges uncovered score
        (startWork f []) = some (m,w) ∧ ExactMenu (Matching.free g s) g.m m ∧
      w.counts.reads = 1 + g.m*6 + m.choices.length*bill.reads ∧
      w.counts.comparisons = g.m + m.choices.length*bill.comparisons + (m.choices.length-1) := by
  intro f
  simpa [startWork] using inspect (fullScan g score price s a) (startWork f [])

theorem fullDomain {bill : Bill} (price : Priced g score bill) : Selection g uncovered score := by
  intro s a _ active
  exact ⟨_,_,_,_,fullScan g score price s a,(Matching.enabled g s).mp active,fun _ _ h => h⟩

theorem pricedCover {bill : Bill} (price : Priced g score bill) :
    start (program g uncovered score) = some initial ∧
    Total (program g uncovered score) initial (result g) :=
  solves g uncovered score (fullDomain g score price)

end ORProof.CoverStack
run_cmd ORProof.audit `ORProof.CoverStack.fullScan
run_cmd ORProof.audit `ORProof.CoverStack.fullWork
run_cmd ORProof.audit `ORProof.CoverStack.fullDomain
run_cmd ORProof.audit `ORProof.CoverStack.pricedCover
