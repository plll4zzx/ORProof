/- A row-major traversal over a predicate on the whole machine frame.
   The body can branch, change the accumulator and vary its instruction count. -/
namespace ORProof.Sweep
open StackMachine Segment

variable {p : Program} {f g : Frame} {A B C : Frame → Prop}

def To (p : Program) (f : Frame) (post : Frame → Prop) : Prop :=
  ∃ g sites, Path p f g sites ∧ post g

def Part (p : Program) (pre post : Frame → Prop) : Prop :=
  ∀ f, pre f → To p f post

theorem stay (h : A f) : To p f A := ⟨f,[],Path.nil,h⟩

theorem move {sites} (step : Path p f g sites) (h : A g) : To p f A := ⟨g,sites,step,h⟩

theorem later {sites} (step : Path p f g sites) (tail : To p g A) : To p f A := by
  obtain ⟨t,ys,path,h⟩ := tail
  exact move (step.thenDo path) h

theorem chain (l : To p f A) (r : Part p A B) : To p f B := by
  obtain ⟨t,_,path,h⟩ := l
  exact later path (r t h)

theorem join (l : Part p A B) (r : Part p B C) : Part p A C :=
  fun f h => chain (l f h) r

theorem iterate (inv : Nat → Frame → Prop) (n : Nat)
    (body : ∀ i, i < n → Part p (inv i) (inv (i+1))) : Part p (inv 0) (inv n) := by
  induction n with
  | zero => exact fun _ h => stay h
  | succ n ih => exact join (ih fun i hi => body i (by omega)) (body n (by omega))

theorem rectangle (n m : Nat) (row : Nat → Frame → Prop) (cell : Nat → Nat → Frame → Prop)
    (enter : ∀ i, i < n → Part p (row i) (cell i 0))
    (step : ∀ i, i < n → ∀ j, j < m → Part p (cell i j) (cell i (j+1)))
    (leave : ∀ i, i < n → Part p (cell i m) (row (i+1))) :
    Part p (row 0) (row n) :=
  iterate row n fun i hi => join (enter i hi) (join (iterate (cell i) m (step i hi)) (leave i hi))

theorem run {post : List Cell → Prop} (h : To p f A) (tail : ∀ t, A t → Auto.From p t post) :
    Auto.From p f post := by
  obtain ⟨t,_,path,ht⟩ := h
  exact Auto.via path (tail t ht)

/-- The loop rank is absent at first entry. Each back edge retains only
    the most recent rank and the history of the enclosing loops. -/
abbrev History := List (Nat × Int)
def history (pc n : Nat) (outer : History) : Nat → History
  | 0 => outer
  | k+1 => (pc,(n : Int) - ↑k)::outer

theorem drops {outer : History} {pc n i : Nat} (fresh : outer.lookup pc = none) :
    ∀ old, (history pc n outer i).lookup pc = some old → (n : Int) - ↑i < old := by
  intro old h
  cases i <;> simp [history,fresh] at h
  omega

theorem eitherTrue {l r : Term} {x y : Int} (left : Yields p f l x) (right : Yields p f r y)
    (ok : x ≠ 0 ∨ y ≠ 0) : Yields p f (.bin .either l r) 1 := by
  intro a
  obtain ⟨b,h,k⟩ := left a
  obtain ⟨c,e,u⟩ := right b
  unfold value at h e
  by_cases skip : x = 0
  · have take := ok.resolve_left (fun bad => bad skip)
    refine ⟨c,?_,k.trans u⟩
    simp [value,evalTerm,bind,StateT.bind,h,skip,e,pure,StateT.pure,binary,bit,take]
  · refine ⟨b,?_,k⟩
    simp [value,evalTerm,bind,StateT.bind,h,skip,pure,StateT.pure]

theorem assertion {proc : Proc} {b : Block} {t : Term}
    (pc : At p f proc b) (inst : b.instr = .check t) (h : Yields p f t 1) :
    Path p f {f with pc := b.next} [(f.proc,f.pc)] := by
  apply single pc
  intro s rest
  obtain ⟨w,hv,k⟩ := validateAll [t] (by simpa using h) (startWork f rest)
  simp only [perform,inst,bind,StateT.bind,hv,Option.bind]
  exact ⟨_,rfl,k.1,k.2⟩

theorem indexedWrite {proc : Proc} {b : Block} {s i : Nat} {pos rhs : Term} {x : Int} {xs : Cell}
    (pc : At p f proc b) (inst : b.instr = .update [⟨s,some pos,rhs⟩])
    (access : Yields p f pos ↑i) (v : Yields p f rhs x)
    (slot : f.locals[s]? = some (some xs)) (bound : i < xs.length) :
    Path p f {f with pc := b.next, locals := f.locals.set s (some (xs.set i x))} [(f.proc,f.pc)] := by
  have room := (List.getElem?_eq_some_iff.mp slot).choose
  apply single pc
  intro st rest
  obtain ⟨a,e,k⟩ := access (startWork f rest)
  obtain ⟨d,q,r⟩ := v a
  simp [perform,inst,List.mapM_cons,prepare,Option.mapM,bind,StateT.bind,e,q,
    Option.bind,commit,requireSome,slot,put,room,bound,guard,pure,StateT.pure]
  exact ⟨_,rfl,(k.trans r).1,(k.trans r).2⟩

/-- A replacement test may break ties either way. Strictly better
    alternatives must be taken and strictly worse alternatives kept out. -/
def Orders (p : Program) (f : Frame) (test : Term) (old new : Int) : Prop :=
  ∃ x, Yields p f test x ∧ (x ≠ 0 → old ≤ new) ∧ (x = 0 → new ≤ old)

theorem orderedBranch {proc : Proc} {b : Block} {test : Term} {old new : Int}
    (pc : At p f proc b) (inst : b.instr = .branch test)
    (ordered : Orders p f test old new) :
    (Path p f {f with pc := b.next} [(f.proc,f.pc)] ∧ old ≤ new) ∨
    (Path p f {f with pc := b.alt} [(f.proc,f.pc)] ∧ new ≤ old) := by
  obtain ⟨x,h,yes,no⟩ := ordered
  have step := branch pc inst h
  by_cases e : x = 0
  · exact Or.inr ⟨by simpa [e] using step,no e⟩
  · exact Or.inl ⟨by simpa [e] using step,yes e⟩

/-- Infer the actual expression and ask Lean to prove both order implications. -/
macro "stack_order" : tactic => `(tactic| (
  unfold Orders
  refine' ⟨_,_,_,_⟩
  rotate_left
  · repeat' first
    | exact literal _
    | exact localRead rfl
    | exact inputRead rfl
    | refine' binaryOp _ _ _ (by simp)
  all_goals
    simp [binary,bit] <;> (repeat' first | omega | split)
    done))

end ORProof.Sweep

run_cmd ORProof.audit `ORProof.Sweep.stay
run_cmd ORProof.audit `ORProof.Sweep.move
run_cmd ORProof.audit `ORProof.Sweep.later
run_cmd ORProof.audit `ORProof.Sweep.chain
run_cmd ORProof.audit `ORProof.Sweep.join
run_cmd ORProof.audit `ORProof.Sweep.iterate
run_cmd ORProof.audit `ORProof.Sweep.rectangle
run_cmd ORProof.audit `ORProof.Sweep.run
run_cmd ORProof.audit `ORProof.Sweep.drops
run_cmd ORProof.audit `ORProof.Sweep.eitherTrue
run_cmd ORProof.audit `ORProof.Sweep.assertion
run_cmd ORProof.audit `ORProof.Sweep.indexedWrite
run_cmd ORProof.audit `ORProof.Sweep.orderedBranch
