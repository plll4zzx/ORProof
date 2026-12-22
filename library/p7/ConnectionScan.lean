namespace ORProof.Connection
open StackMachine Segment GridSearch PairChoice Sweep
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

/-- Keep the completed matrix, both loop counters, and the old temporary
    across a skipped pair. Only the three incumbent slots change on a win. -/
def scanFrame (d : Data) (xs : Cell) (q : Slot) (i : Nat) (col : Slot)
    (u : Pick) (tmp : Slot) (pc : Nat) (loops : History) : Frame :=
  {proc := 0, pc, loops, sizes := [(0,d.n*d.m)]
   locals := [some xs,scalar d.n,q,some [u.gain],scalar u.row,scalar u.col,
     scalar i,col,tmp,none,none]}

def scanRow (d : Data) (xs : Cell) (q : Slot) (i : Nat) : Frame → Prop := fun f =>
  ∃ u col tmp, Best d.grid (i*d.m) u ∧
    f = scanFrame d xs q i col u tmp 13 (history 13 d.n [] i)
def previous (d : Data) (i : Nat) : History := [(13,(d.n : Int) - ↑i)]
def scanCol (d : Data) (xs : Cell) (q : Slot) (i j : Nat) : Frame → Prop := fun f =>
  ∃ u tmp, Best d.grid (i*d.m+j) u ∧
    f = scanFrame d xs q i (scalar j) u tmp 15 (history 15 d.m (previous d i) j)

variable {d : Data} {i j : Nat} {f : Frame} {xs : Cell} {q : Slot} {u : Pick}

def safe (s t : Nat) := Term.bin .either (.bin .le (slot 3) (.num 0))
  (.bin .lt (slot s) (sizeTerm t))

theorem safeIndex {s t k n : Nat} {gain : Int} (a : f.locals[3]? = some (some [gain]))
    (b : f.locals[s]? = some (scalar k)) (c : (model d).inputs[t]? = some [↑n])
    (live : 0 < gain → k < n) : Yields (model d) f (safe s t) 1 := by
  apply eitherTrue (binaryOp (localRead (s := 3) a) (literal 0) .le)
    (binaryOp (localRead (s := s) (x := ↑k) b) (inputRead (s := t) c) .lt)
  by_cases h : 0 < gain
  · right; simp [binary,bit,live h]
  · left; simp [binary,bit,show gain ≤ 0 by omega]

theorem checks {k : Nat} {col tmp : Slot} {pc : Nat} {ls : History}
    (best : Best d.grid k u) :
    ∀ t ∈ [safe 4 1,safe 5 0], Yields (model d) (scanFrame d xs q i col u tmp pc ls) t 1 := by
  intro t h
  rw [List.mem_cons,List.mem_singleton] at h
  rcases h with rfl|rfl
  · exact safeIndex (gain := u.gain) (k := u.row) (n := d.n) rfl rfl rfl fun h => (best.2.1 h).1
  · exact safeIndex (gain := u.gain) (k := u.col) (n := d.m) rfl rfl rfl fun h => (best.2.1 h).2.1

theorem scanEnter (xs : Cell) (q : Slot) (hi : i < d.n) :
    Part (model d) (scanRow d xs q i) (scanCol d xs q i 0) 2 2 := by
  rintro _ ⟨u,col,tmp,best,rfl⟩
  let f := scanFrame d xs q i col u tmp 13 (history 13 d.n [] i)
  have test := loopTest (f := f) (p := model d) (proc := proc) (bl := block 13)
    (r := (d.n : Int) - i) (take := true) ⟨rfl,rfl⟩ rfl
    (by intro t h; rw [List.mem_cons] at h; rcases h with rfl|h
        · stack_arith
        · exact checks best t h)
    (by stack_arith) (by stack_arith) (by omega)
    (drops (pc := 13) (n := d.n) (i := i) (outer := []) rfl)
  let g := scanFrame d xs q i col u tmp 14 (previous d i)
  have init := zero (p := model d) (proc := proc) (bl := block 14) (f := g) (j := 7)
    ⟨rfl,rfl⟩ rfl (show 7 < 11 by decide)
  apply later (lo := 1) (hi := 1) test
  cases i <;> exact move init ⟨u,tmp,best,rfl⟩

def active (d : Data) (i j : Nat) : History := (15,(d.m : Int)-j)::previous d i

theorem advanceCol (tmp : Slot) (best : Best d.grid (i*d.m+j+1) u) :
    To (model d) (scanFrame d xs q i (scalar j) u tmp 21 (active d i j))
      (scanCol d xs q i (j+1)) 1 1 := by
  let f := scanFrame d xs q i (scalar j) u tmp 21 (active d i j)
  have step := assign (p := model d) (proc := proc) (bl := block 21) (f := f)
    (j := 7) (old := ↑j) (x := ↑(j+1 : Nat)) ⟨rfl,rfl⟩ rfl (by stack_arith) rfl
  exact move step ⟨u,tmp,best,rfl⟩

theorem replaceBest (v : Int) :
    Path (model d) (scanFrame d xs q i (scalar j) u (some [v]) 20 (active d i j))
      (scanFrame d xs q i (scalar j) ⟨v,i,j⟩ (some [v]) 21 (active d i j)) [(0,20)] := by
  apply single (proc := proc) (bl := block 20) ⟨rfl,rfl⟩
  intro s rest
  exact ⟨_,rfl,rfl,rfl⟩

theorem scoreEval (hi : i < d.n) (hj : j < d.m)
    (row : f.locals[6]? = some (scalar i)) (col : f.locals[7]? = some (scalar j)) :
    Yields (model d) f (.bin .add (.index (.input 3) (slot 6)) (.index (.input 4) (slot 7)))
      (d.left i + d.right j) := by
  have x := Segment.observed (p := model d) (f := f) (s := 3) (j := i) (x := d.left i)
    (v := List.ofFn fun a : Fin d.n => d.left a.val)
    (localRead (s := 6) row) rfl (by simp [hi])
  have y := Segment.observed (p := model d) (f := f) (s := 4) (j := j) (x := d.right j)
    (v := List.ofFn fun b : Fin d.m => d.right b.val)
    (localRead (s := 7) col) rfl (by simp [hj])
  exact binaryOp x y .add


theorem comparePair (hi : i < d.n) (hj : j < d.m) (ok : d.cost i ≤ d.limit j)
    (tmp : Slot) (best : Best d.grid (i*d.m+j) u) :
    To (model d) (scanFrame d xs q i (scalar j) u tmp 17 (active d i j))
      (scanCol d xs q i (j+1)) 4 5 := by
  let f := scanFrame d xs q i (scalar j) u tmp 17 (active d i j)
  let g := scanFrame d xs q i (scalar j) u tmp 18 (active d i j)
  let v := d.left i + d.right j
  let b := scanFrame d xs q i (scalar j) u (some [v]) 19 (active d i j)
  have valid := assertion (p := model d) (proc := proc) (b := block 17) (f := f)
    ⟨rfl,rfl⟩ rfl (by simpa [bit,ok] using compatibleEval (s := 6) (t := 7) (f := f) hi hj rfl rfl)
  have value := Segment.temp (p := model d) (proc := proc) (bl := block 18) (f := g)
    (j := 8) ⟨rfl,rfl⟩ rfl (scoreEval hi hj rfl rfl) (show 8 < 11 by decide)
  have cmp := orderedBranch (p := model d) (proc := proc) (b := block 19) (f := b)
    (old := u.gain) (new := v) ⟨rfl,rfl⟩ rfl (by stack_order)
  apply later (lo := 2) (hi := 3) (valid.thenDo value)
  rcases cmp with ⟨take,win⟩ | ⟨skip,lose⟩
  · exact widen (later (take.thenDo (replaceBest v)) (advanceCol _ (improve best hi hj ok win))) (by simp) (by simp)
  · exact widen (later skip (advanceCol _ (keep (i := i) best hj (fun _ => lose)))) (by simp) (by simp)

theorem scanVisit (ht : Table d.grid 3 (d.n*d.m) xs) (q : Slot) (hi : i < d.n) (hj : j < d.m) :
    Part (model d) (scanCol d xs q i j) (scanCol d xs q i (j+1)) 3 7 := by
  rintro _ ⟨u,tmp,best,rfl⟩
  let f := scanFrame d xs q i (scalar j) u tmp 15 (history 15 d.m (previous d i) j)
  let b := scanFrame d xs q i (scalar j) u tmp 16 (active d i j)
  have test := loopTest (f := f) (p := model d) (proc := proc) (bl := block 15)
    (r := (d.m : Int) - j) (take := true) ⟨rfl,rfl⟩ rfl
    (by intro t h; rw [List.mem_cons] at h; rcases h with rfl|h
        · stack_arith
        · exact checks best t h)
    (by stack_arith) (by stack_arith) (by omega)
    (drops (pc := 15) (n := d.m) (i := j) (outer := previous d i) rfl)
  have path : Path (model d) f b [(0,15)] := by cases j <;> exact test
  obtain ⟨v,hit,iff⟩ := GridSearch.read ht hi hj
  have a := addressEval (d := d) (f := b) (s := 6) (t := 7) (i := i) (j := j) rfl rfl
  have guard := branch (f := b) (proc := proc) (bl := block 16) ⟨rfl,rfl⟩ rfl
    (binaryOp (Segment.indexed (s := 0) a rfl hit) (literal 3) .eq)
  apply later (lo := 1) (hi := 5) (path.thenDo guard)
  by_cases yes : v = 3
  · simp only [binary,yes,beq_self_eq_true]
    exact widen (comparePair hi hj (iff.mp yes) tmp best) (by simp) (by simp)
  · simp only [binary,beq_eq_false_iff_ne.mpr yes]
    exact widen (advanceCol tmp (keep (i := i) best hj fun h => False.elim (yes (iff.mpr h)))) (by simp) (by simp)

theorem scanExit (xs : Cell) (q : Slot) (_hi : i < d.n) :
    Part (model d) (scanCol d xs q i d.m) (scanRow d xs q (i+1)) 2 2 := by
  rintro _ ⟨u,tmp,best,rfl⟩
  let f := scanFrame d xs q i (scalar d.m) u tmp 15 (history 15 d.m (previous d i) d.m)
  have test := loopTest (f := f) (p := model d) (proc := proc) (bl := block 15)
    (r := (d.m : Int) - d.m) (take := false) ⟨rfl,rfl⟩ rfl
    (by intro t h; rw [List.mem_cons] at h; rcases h with rfl|h
        · stack_arith
        · exact checks best t h)
    (by stack_arith) (by stack_arith) (by omega)
    (drops (pc := 15) (n := d.m) (i := d.m) (outer := previous d i) rfl)
  let g := scanFrame d xs q i (scalar d.m) u tmp 22 (previous d i)
  have step := assign (p := model d) (proc := proc) (bl := block 22) (f := g)
    (j := 6) (old := ↑i) (x := ↑(i+1 : Nat)) ⟨rfl,rfl⟩ rfl (by stack_arith) rfl
  have cleared : setRank f ((d.m : Int) - d.m) false (block 15) = g := by
    simp only [f,g,setRank,scanFrame]
    cases d.m <;> rfl
  rw [cleared] at test
  exact move (test.thenDo step) ⟨u,scalar d.m,tmp,by simpa [Nat.succ_mul] using best,rfl⟩

def winner (d : Data) : Frame → Prop := fun f =>
  ∃ xs q u col tmp, Best d.grid (d.n*d.m) u ∧
    f = scanFrame d xs q d.n col u tmp 23 []

theorem scan (ht : Table d.grid 3 (d.n*d.m) xs) (q : Slot) :
    Part (model d) (scanRow d xs q 0) (winner d) (passEvents d 3) (passEvents d 7) := by
  apply join (l := 1) (h := 1) (rectangle d.n d.m (scanRow d xs q) (scanCol d xs q)
    (fun _ h => scanEnter xs q h) (fun _ h _ k => scanVisit ht q h k) (fun _ h => scanExit xs q h))
  rintro _ ⟨u,col,tmp,best,rfl⟩
  let f := scanFrame d xs q d.n col u tmp 13 (history 13 d.n [] d.n)
  have test := loopTest (f := f) (p := model d) (proc := proc) (bl := block 13)
    (r := (d.n : Int) - d.n) (take := false) ⟨rfl,rfl⟩ rfl
    (by intro t h; rw [List.mem_cons] at h; rcases h with rfl|h
        · stack_arith
        · exact checks best t h)
    (by stack_arith) (by stack_arith) (by omega)
    (drops (pc := 13) (n := d.n) (i := d.n) (outer := []) rfl)
  apply move test
  refine ⟨xs,q,u,col,tmp,best,?_⟩
  simp only [f,setRank,scanFrame]
  cases d.n <;> rfl

end ORProof.Connection

run_cmd ORProof.audit `ORProof.Connection.safeIndex
run_cmd ORProof.audit `ORProof.Connection.checks
run_cmd ORProof.audit `ORProof.Connection.scanEnter
run_cmd ORProof.audit `ORProof.Connection.advanceCol
run_cmd ORProof.audit `ORProof.Connection.replaceBest
run_cmd ORProof.audit `ORProof.Connection.scoreEval
run_cmd ORProof.audit `ORProof.Connection.comparePair
run_cmd ORProof.audit `ORProof.Connection.scanVisit
run_cmd ORProof.audit `ORProof.Connection.scanExit
run_cmd ORProof.audit `ORProof.Connection.scan
