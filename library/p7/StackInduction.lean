import ORProof.StackMachine

/- Compose verified instruction paths without fixing the number of trips.
   Only a complete run from the real initial state can yield a report. -/
namespace ORProof.Auto
open StackMachine Segment

def From (p : Program) (f : Frame) (post : List Cell → Prop) : Prop :=
  ∀ s, s.stack = [f] → Valid p s → Reaches p s post

variable {p : Program} {f g : Frame} {post : List Cell → Prop}

theorem via {sites : List (Nat × Nat)} (path : Path p f g sites)
    (tail : From p g post) : From p f post := by
  intro s stack ok
  obtain ⟨t,es,steps,st,vt,_⟩ := path s [] stack ok
  obtain ⟨xs,u,rest,done⟩ := tail t st vt
  exact ⟨es ++ xs,u,Segment.append steps rest,done⟩

/-- The invariant can relate arbitrary mathematical data to the whole
    frame, including loop history. A back edge must reestablish it at a
    strictly smaller rank. An exit must reach a verified continuation. -/
theorem ranked {α : Type} (inv : α → Frame → Prop) (rank : α → Nat)
    (exit : Frame → Prop)
    (progress : ∀ a u, inv a u → ∃ v sites, Path p u v sites ∧
      (exit v ∨ ∃ b, inv b v ∧ rank b < rank a))
    (leave : ∀ v, exit v → From p v post)
    {start : α} (init : inv start f) : From p f post := by
  generalize eq : rank start = n
  induction n using Nat.strongRecOn generalizing start f with
  | ind n ih =>
    obtain ⟨v,sites,path,out⟩ := progress start f init
    apply via path
    rcases out with stop | ⟨b,hb,lt⟩
    · exact leave v stop
    · exact ih (rank b) (by omega) hb rfl

/-- A counted loop can carry any state described by head. Its body path
    may depend on the index and contain nested control flow. The final
    guard and invariant are checked even when the bound is zero. -/
theorem counted (n : Nat) (head : Nat → Frame) {proc : Proc} {bl : Block}
    {test measure : Term} {assertions : List Term}
    (pc : ∀ i, i ≤ n → At p (head i) proc bl)
    (inst : bl.instr = .loop test assertions measure)
    (holds : ∀ i, i ≤ n → ∀ t ∈ assertions, Yields p (head i) t 1)
    (rank : ∀ i, i ≤ n → Yields p (head i) measure (↑n - ↑i))
    (guarded : ∀ i, i ≤ n → Yields p (head i) test (bit (i < n)))
    (drops : ∀ i, i ≤ n → ∀ old, (head i).loops.lookup (head i).pc = some old →
      (n : Int) - ↑i < old)
    (body : ∀ i, i < n → ∃ sites,
      Path p (setRank (head i) (↑n - ↑i) true bl) (head (i+1)) sites)
    (tail : From p (setRank (head n) 0 false bl) post) : From p (head 0) post := by
  refine ranked (fun i f => i ≤ n ∧ f = head i) (fun i => n-i)
    (fun f => f = setRank (head n) 0 false bl) ?_ ?_ (start := 0) ⟨Nat.zero_le _,rfl⟩
  · rintro i _ ⟨le,rfl⟩
    have step := loopTest (pc i le) inst (holds i le) (rank i le) (guarded i le)
      (by omega) (drops i le)
    by_cases lt : i < n
    · simp only [decide_eq_true lt] at step
      obtain ⟨xs,iter⟩ := body i lt
      exact ⟨_,_,step.thenDo iter,.inr ⟨i+1,⟨lt,rfl⟩,by change n-(i+1) < n-i; omega⟩⟩
    · have eq : i = n := by omega
      subst i
      simp only [decide_eq_false lt,Int.sub_self] at step
      exact ⟨_,_,step,.inl rfl⟩
  · rintro _ rfl
    exact tail

/-- Finish at a top-level instruction. Preserve the actual event and
    account even though the client postcondition only observes the answer. -/
theorem returning {proc : Proc} {bl : Block} {ys : List Cell}
    (pc : At p f proc bl)
    (effect : ∀ s, ∃ w, perform p s f [] proc bl (startWork f []) =
      some ({s with stack := [], answer := some ys},w))
    (spec : post ys) : From p f post := by
  intro s stack ok
  obtain ⟨w,h⟩ := effect s
  let u : State := {s with stack := [], answer := some ys}
  obtain ⟨t,c,empty,_⟩ := charged (p := p) (s := u) ok w
  have edge : step p s = some (w.event,t) := by
    simp [startWork] at h
    simp [step,stack,pc.1,pc.2,h,show charge {s with stack := [], answer := some ys} w = some t from c]
  apply advance edge
  apply finish empty _ spec
  have hit : u.account.phases[u.phase]? = some (u.account.phases.get ⟨u.phase,ok.1⟩) := by
    simp [show u.phase < u.account.phases.length from ok.1]
  simp only [charge,hit,bind,Option.bind,pure,Option.some.injEq] at c
  rw [← c]

/-- Reduce eager integer terms using checked operand reads. This is a
    proof search rule, not an alternative evaluator for machine terms. -/
theorem valueEq {t : Term} {x y : Int} (value : Yields p f t x)
    (eq : x = y) : Yields p f t y := eq ▸ value

macro "stack_arith" : tactic => `(tactic| (
  apply valueEq
  · repeat' first
    | exact literal _
    | exact localRead rfl
    | exact inputRead rfl
    | refine' binaryOp _ _ _ (by simp)
  · simp [binary,bit,Int.ofNat_eq_coe] <;> (repeat' first | omega | split)
    done))

end ORProof.Auto

run_cmd ORProof.audit `ORProof.Auto.via
run_cmd ORProof.audit `ORProof.Auto.ranked
run_cmd ORProof.audit `ORProof.Auto.counted
run_cmd ORProof.audit `ORProof.Auto.returning
run_cmd ORProof.audit `ORProof.Auto.valueEq
