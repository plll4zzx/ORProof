namespace ORProof.Connection
open StackMachine Segment GridSearch PairChoice Sweep
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def proc := submitted.procs[0]'(by decide)
def block (pc : Nat) := proc.blocks[pc]?.getD ⟨.phase 0,0,0⟩
def model (d : Data) : Program :=
  ⟨[[↑d.m],[↑d.n],cells d.n d.cost,List.ofFn fun i : Fin d.n => d.left i.val,
    List.ofFn fun j : Fin d.m => d.right j.val,cells d.m d.limit],submitted.procs⟩

abbrev Slot := Option Cell
def scalar (i : Nat) : Slot := some [↑i]
def sizeTerm (s : Nat) := Term.load (.input s)
def slot (s : Nat) := Term.load (.slot s)
def address (s t : Nat) := Term.bin .add (.bin .mul (slot s) (sizeTerm 0)) (slot t)
def compatible (s t : Nat) := Term.bin .le (.index (.input 2) (slot s)) (.index (.input 5) (slot t))

variable {d : Data} {i j : Nat} {f : Frame} {xs : Cell} {q : Slot}

theorem addressEval {s t : Nat} (row : f.locals[s]? = some (scalar i))
    (col : f.locals[t]? = some (scalar j)) :
    Yields (model d) f (address s t) ↑(i*d.m+j) := by
  simpa only [address,slot,sizeTerm,binary,Int.natCast_add,Int.natCast_mul] using
    binaryOp (binaryOp (localRead (p := model d) (f := f) (s := s) (x := ↑i) row)
      (inputRead (s := 0) (x := ↑d.m) rfl) .mul) (localRead (s := t) (x := ↑j) col) .add

theorem compatibleEval {s t : Nat} (hi : i < d.n) (hj : j < d.m)
    (row : f.locals[s]? = some (scalar i)) (col : f.locals[t]? = some (scalar j)) :
    Yields (model d) f (compatible s t) (bit (d.cost i ≤ d.limit j)) := by
  have x := Segment.observed (p := model d) (f := f) (s := 2) (j := i) (x := ↑(d.cost i))
    (v := cells d.n d.cost) (localRead (s := s) row) rfl (by simp [cells,hi])
  have y := Segment.observed (p := model d) (f := f) (s := 5) (j := j) (x := ↑(d.limit j))
    (v := cells d.m d.limit) (localRead (s := t) col) rfl (by simp [cells,hj])
  simpa [compatible,slot,binary] using binaryOp x y .le

/-- First pass. Preserve the uninitialized inner counter when no row runs. -/
def writeFrame (d : Data) (i : Nat) (col : Slot) (xs : Cell) (pc : Nat) (loops : History) : Frame :=
  {proc := 0, pc, loops, sizes := [(0,d.n*d.m)]
   locals := [some xs,scalar i,col,none,none,none,none,none,none,none,none]}

def outer (d : Data) (i : Nat) : Frame → Prop := fun f =>
  ∃ xs q, Table d.grid 3 (i*d.m) xs ∧ f = writeFrame d i q xs 2 (history 2 d.n [] i)
def past (d : Data) (i : Nat) : History := [(2,(d.n : Int) - ↑i)]
def inner (d : Data) (i j : Nat) : Frame → Prop := fun f =>
  ∃ xs, Table d.grid 3 (i*d.m+j) xs ∧
    f = writeFrame d i (scalar j) xs 4 (history 4 d.m (past d i) j)

theorem openRow (hi : i < d.n) : Part (model d) (outer d i) (inner d i 0) 2 2 := by
  rintro _ ⟨xs,q,ht,rfl⟩
  let f := writeFrame d i q xs 2 (history 2 d.n [] i)
  have test := loopTest (f := f) (p := model d) (proc := proc) (bl := block 2)
    (r := (d.n : Int) - i) (take := true) ⟨rfl,rfl⟩ rfl
    (by intro t h; simp only [List.mem_singleton] at h; subst t; stack_arith)
    (by stack_arith) (by stack_arith) (by omega) (drops (pc := 2) (n := d.n) (i := i) (outer := []) rfl)
  let g := writeFrame d i q xs 3 (past d i)
  have init := zero (p := model d) (proc := proc) (bl := block 3) (f := g) (j := 2)
    ⟨rfl,rfl⟩ rfl (show 2 < 11 by decide)
  apply later (lo := 1) (hi := 1) test
  cases i <;> exact move init ⟨xs,ht,rfl⟩

theorem nextCol (xs : Cell) (ht : Table d.grid 3 (i*d.m+j+1) xs) :
    To (model d) (writeFrame d i (scalar j) xs 7 ((4,(d.m : Int)-j)::past d i))
      (inner d i (j+1)) 1 1 := by
  let f := writeFrame d i (scalar j) xs 7 ((4,(d.m : Int)-j)::past d i)
  have step := assign (p := model d) (proc := proc) (bl := block 7) (f := f)
    (j := 2) (old := ↑j) (x := ↑(j+1 : Nat)) ⟨rfl,rfl⟩ rfl (by stack_arith) rfl
  exact move step ⟨xs,ht,rfl⟩

theorem visit (hi : i < d.n) (hj : j < d.m) :
    Part (model d) (inner d i j) (inner d i (j+1)) 3 4 := by
  rintro _ ⟨xs,ht,rfl⟩
  let f := writeFrame d i (scalar j) xs 4 (history 4 d.m (past d i) j)
  let ls := (4,(d.m : Int)-j)::past d i
  let b := writeFrame d i (scalar j) xs 5 ls
  have test := loopTest (f := f) (p := model d) (proc := proc) (bl := block 4)
    (r := (d.m : Int) - j) (take := true) ⟨rfl,rfl⟩ rfl
    (by intro t h; simp only [List.mem_singleton] at h; subst t; stack_arith)
    (by stack_arith) (by stack_arith) (by omega)
    (drops (pc := 4) (n := d.m) (i := j) (outer := past d i) rfl)
  have path : Path (model d) f b [(0,4)] := by cases j <;> exact test
  have guard := branch (f := b) (proc := proc) (bl := block 5) ⟨rfl,rfl⟩ rfl
    (compatibleEval (s := 1) (t := 2) hi hj rfl rfl)
  apply later (lo := 1) (hi := 2) (path.thenDo guard)
  by_cases ok : d.cost i ≤ d.limit j
  · simp only [decide_eq_true ok]
    let w := writeFrame d i (scalar j) xs 6 ls
    have lt : i*d.m+j < xs.length := by rw [ht.1]; exact bound (g := d.grid) hi hj
    have set := indexedWrite (f := w) (p := model d) (s := 0) (proc := proc) (b := block 6)
      ⟨rfl,rfl⟩ rfl (addressEval (s := 1) (t := 2) (i := i) (j := j) rfl rfl)
      (literal 3) rfl lt
    exact widen (later set (nextCol _ (mark (g := d.grid) (i := i) ht hj ok))) (by simp) (by simp)
  · simp only [decide_eq_false ok]
    exact widen (nextCol xs (omitCell (g := d.grid) (i := i) ht hj ok)) (by simp) (by simp)

theorem closeRow (_hi : i < d.n) : Part (model d) (inner d i d.m) (outer d (i+1)) 2 2 := by
  rintro _ ⟨xs,ht,rfl⟩
  let f := writeFrame d i (scalar d.m) xs 4 (history 4 d.m (past d i) d.m)
  have test := loopTest (f := f) (p := model d) (proc := proc) (bl := block 4)
    (r := (d.m : Int) - d.m) (take := false) ⟨rfl,rfl⟩ rfl
    (by intro t h; simp only [List.mem_singleton] at h; subst t; stack_arith)
    (by stack_arith) (by stack_arith) (by omega)
    (drops (pc := 4) (n := d.m) (i := d.m) (outer := past d i) rfl)
  let g := writeFrame d i (scalar d.m) xs 8 (past d i)
  have step := assign (p := model d) (proc := proc) (bl := block 8) (f := g)
    (j := 1) (old := ↑i) (x := ↑(i+1 : Nat)) ⟨rfl,rfl⟩ rfl (by stack_arith) rfl
  have cleared : setRank f ((d.m : Int) - d.m) false (block 4) = g := by
    simp only [f,g,setRank,writeFrame]
    cases d.m <;> rfl
  rw [cleared] at test
  exact move (test.thenDo step) ⟨xs,scalar d.m,by simpa [Nat.succ_mul] using ht,rfl⟩

def ready (d : Data) : Frame → Prop := fun f =>
  ∃ xs q, Table d.grid 3 (d.n*d.m) xs ∧ f = writeFrame d d.n q xs 9 []

-- Include the outer exit test even when the rectangle has no rows.
def passEvents (d : Data) (cell : Nat) := d.n * (2 + (d.m * cell + 2)) + 1

theorem buildTable (d : Data) : Part (model d) (outer d 0) (ready d) (passEvents d 3) (passEvents d 4) := by
  apply join (l := 1) (h := 1) (rectangle d.n d.m (outer d) (inner d)
    (fun _ h => openRow h) (fun _ h _ k => visit h k) (fun _ h => closeRow h))
  rintro _ ⟨xs,q,ht,rfl⟩
  let f := writeFrame d d.n q xs 2 (history 2 d.n [] d.n)
  have test := loopTest (f := f) (p := model d) (proc := proc) (bl := block 2)
    (r := (d.n : Int) - d.n) (take := false) ⟨rfl,rfl⟩ rfl
    (by intro t h; simp only [List.mem_singleton] at h; subst t; stack_arith)
    (by stack_arith) (by stack_arith) (by omega)
    (drops (pc := 2) (n := d.n) (i := d.n) (outer := []) rfl)
  apply move test
  refine ⟨xs,q,ht,?_⟩
  simp only [f,setRank,writeFrame]
  cases d.n <;> rfl

end ORProof.Connection

run_cmd ORProof.audit `ORProof.Connection.addressEval
run_cmd ORProof.audit `ORProof.Connection.compatibleEval
run_cmd ORProof.audit `ORProof.Connection.openRow
run_cmd ORProof.audit `ORProof.Connection.nextCol
run_cmd ORProof.audit `ORProof.Connection.visit
run_cmd ORProof.audit `ORProof.Connection.closeRow
run_cmd ORProof.audit `ORProof.Connection.buildTable
