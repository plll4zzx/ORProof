import ORProof.StackMachine

/- An arbitrary number of iterations, one symbolic body. Registers are
   specified by their mathematical values after i items, without counters
   for program locations, saved loop ranks or account histories. -/
namespace ORProof.Auto
open StackMachine Segment

variable {p : Program} {f g : Frame} {post : List Cell → Prop} {proc : Proc} {bl : Block}

def Connect (p : Program) (f g : Frame) := ∃ sites, Path p f g sites

theorem sameFrame (same : f = g) : Connect p f g :=
  same ▸ ⟨[],Path.nil⟩

theorem connectStep {sites} {u : Frame} (path : Path p f u sites)
    (next : Connect p u g) : Connect p f g := by
  obtain ⟨_,tail⟩ := next
  exact ⟨_,path.thenDo tail⟩

theorem beginFrame {s : State} (stack : s.stack = [f]) (valid : Valid p s)
    (tail : From p f post) : Reaches p s post := tail s stack valid

def registers (xs : List Int) : Store := xs.map (fun v => some [v])

private def history (pc n : Nat) : Nat → List (Nat × Int)
  | 0 => []
  | i+1 => [(pc, (n : Int) - ↑i)]

private theorem clean (pc n i : Nat) :
    (history pc n i).filter (fun a => a.1 != pc) = [] := by
  cases i <;> simp [history]

/-- The checked type binds the control flow, rank, accesses and all the
    values on the back edge. No bound on input size or iteration count. -/
theorem stream (n : Nat) (vals : Nat → Store)
    {test rank : Term} {inv : List Term}
    (pc : At p f proc bl) (inst : bl.instr = .loop test inv rank)
    (base : f.locals = vals 0) (fresh : f.loops = [])
    (facts : ∀ i, i ≤ n → ∀ a ∈ inv,
      Yields p {f with locals := vals i, loops := history f.pc n i} a 1)
    (measure : ∀ i, i ≤ n →
      Yields p {f with locals := vals i, loops := history f.pc n i} rank (↑n - ↑i))
    (guarded : ∀ i, i ≤ n →
      Yields p {f with locals := vals i, loops := history f.pc n i} test (bit (i < n)))
    (body : ∀ i, i < n →
      Connect p {f with pc := bl.next, locals := vals i, loops := [(f.pc,↑n - ↑i)]}
        {f with locals := vals (i+1), loops := [(f.pc,↑n - ↑i)]})
    (exit : From p {f with pc := bl.alt, locals := vals n, loops := []} post) :
    From p f post := by
  let head := fun i => {f with locals := vals i, loops := history f.pc n i}
  have eq : f = head 0 := by simp [head,history,← base,← fresh]
  suffices From p (head 0) post by exact eq.symm ▸ this
  apply counted n head (fun _ _ => pc) inst facts measure guarded
  · intro i hi old h
    cases i <;> simp [head,history] at h
    omega
  · intro i hi
    simp only [head,setRank,clean,ite_true]
    exact body i hi
  · simp only [head,setRank,clean,Bool.false_eq_true,ite_false]
    exact exit

end ORProof.Auto
run_cmd ORProof.audit `ORProof.Auto.sameFrame
run_cmd ORProof.audit `ORProof.Auto.connectStep
run_cmd ORProof.audit `ORProof.Auto.beginFrame
run_cmd ORProof.audit `ORProof.Auto.stream
namespace ORProof.Auto
open StackMachine Segment

variable {p : Program} {f g : Frame} {proc : Proc} {bl : Block} {test : Term} {x : Int}

/-- Both successors must reestablish the same mathematical invariant. -/
theorem connectBranch (pc : At p f proc bl) (inst : bl.instr = .branch test)
    (value : Yields p f test x)
    (yes : x ≠ 0 → Connect p {f with pc := bl.next} g)
    (no : x = 0 → Connect p {f with pc := bl.alt} g) : Connect p f g := by
  apply connectStep (branch pc inst value)
  by_cases h : x = 0
  · simpa [h] using no h
  · simpa [h] using yes h

theorem exitBranch {post : List Cell → Prop} (pc : At p f proc bl)
    (inst : bl.instr = .branch test) (value : Yields p f test x)
    (yes : x ≠ 0 → From p {f with pc := bl.next} post)
    (no : x = 0 → From p {f with pc := bl.alt} post) : From p f post := by
  apply via (branch pc inst value)
  by_cases h : x = 0
  · simpa [h] using no h
  · simpa [h] using yes h

macro "stack_rhs" : tactic => `(tactic| (
  repeat' first
    | exact literal _
    | exact localRead rfl
    | exact inputRead rfl
    | (apply observed
       · exact localRead rfl
       · rfl
       · simp [*] <;> rfl)
    | apply binaryOp
    | simp
  done))

macro "stream_step" : tactic => `(tactic| (
  first | apply connectStep | apply via
  · apply assign
    · constructor <;> rfl
    · rfl
    · stack_rhs
    · rfl))

macro "stream_branch" : tactic => `(tactic| (
  first | apply connectBranch | apply exitBranch
  · constructor <;> rfl
  · rfl
  · stack_rhs
  all_goals intro h))

open Lean Elab Tactic in
elab "on_connection " tac:tacticSeq : tactic => withMainContext do
  if (← getMainTarget).isAppOf ``Connect then evalTactic tac

macro "stream_return" : tactic => `(tactic| (
  refine returning ⟨rfl,rfl⟩ (fun _ => ⟨_,rfl⟩) ?_
  intro r answer
  rw [answer]
  repeat apply Exists.intro
  constructor
  · rfl))

/-- Unroll only the straight-line initialization. The bound below applies
    to the number of instructions before the loop, never to its trips. -/
macro "stream_start " fuel:num : tactic => `(tactic| (
  apply complete
  · rfl
  iterate $fuel
    apply advance
    · rfl
  refine beginFrame rfl ⟨show 3 < 6 by decide,rfl⟩ ?_))

macro "stream_init" : tactic => `(tactic| (
  apply via
  · first
    | (apply ORProof.Segment.zero
       · constructor <;> rfl
       · rfl
       · exact of_decide_eq_true rfl)
    | (apply ORProof.Segment.temp
       · constructor <;> rfl
       · rfl
       · stack_rhs
       · exact of_decide_eq_true rfl)))

/-- Skip expansion of the entire account at every scalar initialization.
    The segment lemmas preserve the real path and the real account. -/
macro "stream_scalars " count:num : tactic => `(tactic| (
  stream_start 0
  iterate $count stream_init))

/-- Keep the initial register values from the proposed invariant only
    after checking definitional equality against the actual current frame.
    A fresh loop cannot discard a saved rank or a pending caller target. -/
def plainFrame (pc : Nat) (xs : Store) : Frame := {proc := 0, pc, locals := xs}

open Lean Meta Elab Tactic in
elab "stream_head " vals:term : tactic => withMainContext do
  let g ← getMainGoal
  let goal ← instantiateMVars (← g.getType)
  unless goal.isAppOfArity ``From 3 do throwError "expected a verified continuation"
  let args := goal.getAppArgs
  let pc ← whnf (← mkAppM ``Frame.pc #[args[1]!])
  let xs ← elabTermEnsuringType vals (mkConst ``Store)
  let frame ← whnf (← mkAppM ``plainFrame #[pc, xs])
  replaceMainGoal [← g.change (mkAppN goal.getAppFn (args.set! 1 frame))]

/-- Split branches and verify scalar updates, leaving a frame equality
    per path plus the exit continuation. Unsupported blocks or insufficient
    proof search leave an unproved back edge. -/
macro "stack_stream " n:term " with " vals:term " steps " fuel:num : tactic => `(tactic| (
  stream_head (($vals : Nat → Store) 0)
  refine stream $n $vals ⟨rfl,rfl⟩ rfl ?_ rfl ?_ ?_ ?_ ?_ ?_
  · rfl
  · intro i h
    simp only [List.forall_mem_cons,List.forall_mem_nil,and_true]
    repeat' first | apply And.intro | stack_arith | trivial | (intro t ht; contradiction)
  · intro i hi
    stack_arith
  · intro i hi
    stack_arith
  intro i hi
  iterate $fuel
    all_goals on_connection first | stream_step | stream_branch | skip
  all_goals on_connection apply sameFrame))

end ORProof.Auto
run_cmd ORProof.audit `ORProof.Auto.connectBranch
run_cmd ORProof.audit `ORProof.Auto.exitBranch
