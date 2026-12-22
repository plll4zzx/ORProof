/- A row-major traversal over a predicate on the whole machine frame.
   The body can branch, change the accumulator and vary its instruction count. -/
namespace ORProof.Sweep
open StackMachine Segment

variable {p : Program} {f g : Frame} {A B C : Frame → Prop}

variable {lo hi l h : Nat}

def To (p : Program) (f : Frame) (post : Frame → Prop) (lo hi : Nat) : Prop :=
  ∃ g sites, Path p f g sites ∧ post g ∧ lo ≤ sites.length ∧ sites.length ≤ hi

def Part (p : Program) (pre post : Frame → Prop) (lo hi : Nat) : Prop :=
  ∀ f, pre f → To p f post lo hi

theorem stay (ok : A f) : To p f A 0 0 := ⟨f,[],Path.nil,ok,by decide,by decide⟩

theorem move {sites} (step : Path p f g sites) (ok : A g) : To p f A sites.length sites.length :=
  ⟨g,sites,step,ok,Nat.le_refl _,Nat.le_refl _⟩

theorem widen (path : To p f A lo hi) (lower : l ≤ lo) (upper : hi ≤ h) : To p f A l h := by
  obtain ⟨t,ys,steps,ok,a,b⟩ := path
  exact ⟨t,ys,steps,ok,Nat.le_trans lower a,Nat.le_trans b upper⟩

theorem later {sites} (step : Path p f g sites) (tail : To p g A lo hi) :
    To p f A (lo + sites.length) (hi + sites.length) := by
  obtain ⟨t,ys,path,ok,a,b⟩ := tail
  exact ⟨t,_,step.thenDo path,ok,by rw [List.length_append]; omega,by rw [List.length_append]; omega⟩

theorem chain (first : To p f A lo hi) (next : Part p A B l h) :
    To p f B (lo+l) (hi+h) := by
  obtain ⟨t,xs,p1,ok,a,b⟩ := first
  obtain ⟨u,ys,p2,done,c,d⟩ := next t ok
  exact ⟨u,_,p1.thenDo p2,done,by rw [List.length_append]; omega,by rw [List.length_append]; omega⟩

theorem join (first : Part p A B lo hi) (next : Part p B C l h) : Part p A C (lo+l) (hi+h) :=
  fun f ok => chain (first f ok) next

theorem iterate (inv : Nat → Frame → Prop) (n : Nat)
    (body : ∀ i, i < n → Part p (inv i) (inv (i+1)) lo hi) :
    Part p (inv 0) (inv n) (n*lo) (n*hi) := by
  induction n with
  | zero => simpa only [Nat.zero_mul] using (show Part p (inv 0) (inv 0) 0 0 from fun _ ok => stay ok)
  | succ n ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact join (ih fun i lt => body i (by omega)) (body n (by omega))

theorem rectangle {x y : Nat} (n m : Nat) (row : Nat → Frame → Prop) (cell : Nat → Nat → Frame → Prop)
    (enter : ∀ i, i < n → Part p (row i) (cell i 0) l h)
    (step : ∀ i, i < n → ∀ j, j < m → Part p (cell i j) (cell i (j+1)) lo hi)
    (leave : ∀ i, i < n → Part p (cell i m) (row (i+1)) x y) :
    Part p (row 0) (row n) (n*(l+(m*lo+x))) (n*(h+(m*hi+y))) :=
  iterate row n fun i lt => join (enter i lt) (join (iterate (cell i) m (step i lt)) (leave i lt))

theorem run {post : List Cell → Prop} (path : To p f A lo hi) (tail : ∀ t, A t → Auto.From p t post) :
    Auto.From p f post := by
  obtain ⟨t,_,steps,ht,_⟩ := path
  exact Auto.via steps (tail t ht)

/-- A final instruction must actually return the claimed cells on the empty caller stack. -/
def Terminal (p : Program) (post : List Cell → Prop) (f : Frame) : Prop :=
  ∃ proc bl ys, At p f proc bl ∧ post ys ∧
    ∀ s, ∃ w, perform p s f [] proc bl (startWork f []) =
      some ({s with stack := [], answer := some ys},w)

/-- Count actual machine events, including the return. The cost follows the same
    path as the postcondition. No separate execution or supplied trace is used. -/
theorem events {s : State} {post : List Cell → Prop} (init : start p = some s)
    (stack : s.stack = [f]) (ok : Valid p s) (route : To p f (Terminal p post) lo hi) :
    ∃ r : Report, check p r = true ∧ post r.answer ∧
      lo+1 ≤ r.events.length ∧ r.events.length ≤ hi+1 ∧
      ∀ other : Report, check p other = true → r = other := by
  obtain ⟨g,sites,path,⟨proc,bl,ys,pc,result,effect⟩,lb,ub⟩ := route
  obtain ⟨t,es,steps,st,vt,map⟩ := path s [] stack ok
  have len : es.length = sites.length := by rw [← map,List.length_map]
  obtain ⟨w,act⟩ := effect t
  let u : State := {t with stack := [],answer := some ys}
  obtain ⟨v,c,empty,_⟩ := charged (p := p) (s := u) vt w
  have edge : step p t = some (w.event,v) := by
    simp [startWork] at act
    simp [step,st,pc.1,pc.2,act,show charge {t with stack := [], answer := some ys} w = some v from c]
  have answer : v.answer = some ys := by
    have hit : u.account.phases[u.phase]? = some (u.account.phases.get ⟨u.phase,vt.1⟩) := by
      simp [show u.phase < u.account.phases.length from vt.1]
    simp only [charge,hit,bind,Option.bind,pure,Option.some.injEq] at c
    rw [← c]
  let r : Report := ⟨es ++ [w.event],ys,v.account⟩
  have cert : Certified p r :=
    ⟨s,v,init,Segment.append steps (.cons edge (.nil _)),empty,answer,rfl⟩
  refine ⟨r,(StackMachine.exact p r).mpr cert,result,?_,?_,
    fun _ other => StackMachine.unique cert ((StackMachine.exact p _).mp other)⟩
  · simpa [r,len] using lb
  · simpa [r,len] using ub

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
run_cmd ORProof.audit `ORProof.Sweep.widen
run_cmd ORProof.audit `ORProof.Sweep.later
run_cmd ORProof.audit `ORProof.Sweep.chain
run_cmd ORProof.audit `ORProof.Sweep.join
run_cmd ORProof.audit `ORProof.Sweep.iterate
run_cmd ORProof.audit `ORProof.Sweep.rectangle
run_cmd ORProof.audit `ORProof.Sweep.run
run_cmd ORProof.audit `ORProof.Sweep.events
run_cmd ORProof.audit `ORProof.Sweep.drops
run_cmd ORProof.audit `ORProof.Sweep.eitherTrue
run_cmd ORProof.audit `ORProof.Sweep.assertion
run_cmd ORProof.audit `ORProof.Sweep.indexedWrite
run_cmd ORProof.audit `ORProof.Sweep.orderedBranch
