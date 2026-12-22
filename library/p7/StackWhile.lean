import ORProof.StackMachine

/- A scalar while rule. The invariant, variant and guard are those in the
   linked program. They are evaluated by the actual stack machine. -/
namespace ORProof.Auto
open StackMachine Segment

variable {p : Program} {f g : Frame} {post : List Cell → Prop}
  {proc : Proc} {bl : Block} {inv : List Term} {rank test : Term}

def AllScalars : Nat → (List Int → Prop) → Prop
  | 0, pred => pred []
  | n+1, pred => ∀ x : Int, AllScalars n (fun xs => pred (x::xs))

theorem forScalars {n : Nat} {pred : List Int → Prop} (h : AllScalars n pred)
    {xs : List Int} (len : xs.length = n) : pred xs := by
  induction xs generalizing n pred with
  | nil => subst n; exact h
  | cons x xs ih =>
    subst n
    exact ih (pred := fun ys => pred (x::ys)) (h x) rfl

def values (s : Store) : List Int := s.map (fun x => (x.getD []).headD 0)

def saved (pc : Nat) (old : Option Int) : List (Nat × Int) :=
  old.toList.map (fun r => (pc,r))

def Ready (p : Program) (f : Frame) (inv : List Term) (rank : Term) (r : Int) :=
  (∀ t ∈ inv, Yields p f t 1) ∧ Yields p f rank r ∧ 0 ≤ r

/-- The real back edge must arrive at the same header with a smaller
    nonnegative measure, including on the final iteration. -/
def Reentry (p : Program) (base : Frame) (inv : List Term) (rank : Term)
    (r : Int) (g : Frame) : Prop :=
  g = {base with locals := registers (values g.locals), loops := [(base.pc,r)]} ∧
  (values g.locals).length = base.locals.length ∧
  ∃ s, Ready p g inv rank s ∧ s < r

theorem whileLoop (k : Nat) (pc : At p f proc bl) (inst : bl.instr = .loop test inv rank)
    (size : f.locals.length = k) (init : f.locals = registers (values f.locals))
    (fresh : f.loops = []) (start : ∃ r, Ready p f inv rank r)
    (step : AllScalars k fun xs => ∀ old r,
      let u := {f with locals := registers xs, loops := saved f.pc old}
      Ready p u inv rank r →
      ∃ b, Yields p u test (bit b) ∧
        (b = true → (∀ g, Reentry p f inv rank r g → From p g post) →
          From p {f with locals := registers xs, loops := [(f.pc,r)], pc := bl.next} post) ∧
        (b = false → From p {f with locals := registers xs, loops := [], pc := bl.alt} post)) :
    From p f post := by
  have go : ∀ (n : Nat) (g : Frame) (old : Option Int) (r : Int),
      g = {f with locals := registers (values g.locals), loops := saved f.pc old} →
      (values g.locals).length = k → Ready p g inv rank r →
      (∀ a, old = some a → r < a) → r.toNat = n → From p g post := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro g old r frame len ready lt bound
      obtain ⟨b,h,yes,no⟩ := forScalars step len old r (frame ▸ ready)
      have atG : At p g proc bl := by rw [frame]; exact pc
      have drops : ∀ a, g.loops.lookup g.pc = some a → r < a := by
        rw [frame]
        cases old <;> simp [saved] at * <;> omega
      have edge := loopTest atG inst ready.1 ready.2.1
        (show Yields p g test (bit b) by rw [frame]; exact h) ready.2.2 drops
      apply via edge
      rw [frame]
      have cleared : (saved f.pc old).filter (fun a => a.1 != f.pc) = [] := by
        cases old <;> simp [saved]
      cases b
      · simpa only [setRank,cleared,Bool.false_eq_true,ite_false] using no rfl
      · simp only [setRank,cleared,ite_true]
        apply yes rfl
        rintro v ⟨same,length,s,good,less⟩
        have lo := good.2.2
        exact ih s.toNat (by omega) v (some r) s same (length.trans size) good
          (by simp [less]) rfl
  obtain ⟨r,ready⟩ := start
  apply go r.toNat f none r _ _ ready (by simp) rfl
  · simp only [saved,Option.toList_none,List.map_nil,← init,← fresh]
  · simpa [values] using size

theorem yielded {x y : Int} (a : Yields p f test x) (b : Yields p f test y) : x = y := by
  obtain ⟨_,ha,_⟩ := a (startWork f [])
  obtain ⟨_,hb,_⟩ := b (startWork f [])
  exact (Prod.mk.inj (Option.some.inj (ha.symm.trans hb))).1

end ORProof.Auto
run_cmd ORProof.audit `ORProof.Auto.forScalars
run_cmd ORProof.audit `ORProof.Auto.whileLoop
run_cmd ORProof.audit `ORProof.Auto.yielded

namespace ORProof.Auto
open StackMachine Segment
variable {p : Program} {f : Frame} {t : Term} {ts : List Term} {P : Prop} {r x : Int}

theorem useFact (facts : ∀ u ∈ t::ts, Yields p f u 1)
    (actual : Yields p f t x)
    (next : x = 1 → (∀ u ∈ ts, Yields p f u 1) → P) : P :=
  next (yielded actual (facts t (by simp))) (fun u h => facts u (by simp [h]))

theorem useMeasure (rank : Yields p f t r) (actual : Yields p f t x)
    (next : r = x → P) : P := next (yielded rank actual)

theorem useGuard {Q : Bool → Prop} {b : Bool} (actual : Yields p f t x)
    (same : x = bit b) (next : Q b) : ∃ v, Yields p f t (bit v) ∧ Q v :=
  ⟨b,valueEq actual same,next⟩

theorem scalarInit {proc : Proc} {bl : Block} {j : Nat}
    (pc : At p f proc bl) (inst : bl.instr = .init j false none t)
    (rhs : Yields p f t x) (room : j < f.locals.length) :
    Path p f {f with pc := bl.next, locals := f.locals.set j (some [x])} [(f.proc,f.pc)] := by
  apply single pc
  intro s rest
  obtain ⟨a,e,k⟩ := rhs (startWork f rest)
  have read : cell p f t (startWork f rest) = some ([x],a) := by
    cases t <;> try solve | simp [cell,bind,StateT.bind,e,pure,StateT.pure]
    case load ref =>
      simp only [value,evalTerm,bind,StateT.bind] at e
      cases h : readCell p f ref none (startWork f rest) with
      | none => simp [h] at e
      | some pair =>
        rcases pair with ⟨_|⟨v,_|vs⟩,w⟩ <;> simp [h,pure,StateT.pure] at e
        all_goals try exact nomatch (show (none : Option (Int × Work)) = some (x,a) from e)
        simp [cell,h,e]
  simp [perform,inst,read,bind,StateT.bind,Option.bind,put,room,guard,pure,StateT.pure]
  exact ⟨_,rfl,k.1,k.2⟩

macro "scalar_init" : tactic => `(tactic| (
  apply via
  · apply scalarInit
    · constructor <;> rfl
    · rfl
    · stack_rhs
    · exact of_decide_eq_true rfl))

macro "scalar_arith" : tactic => `(tactic| (
  simp [binary,bit,Int.ofNat_eq_coe] at * <;> omega))

macro "scalar_ready" : tactic => `(tactic| (
  unfold Ready
  constructor
  · simp only [List.forall_mem_cons,List.forall_mem_nil,and_true]
    repeat' apply And.intro
    all_goals try (solve | intro t ht; contradiction)
    all_goals
      apply valueEq
      · stack_rhs
      · scalar_arith
  constructor
  · stack_rhs
  · scalar_arith))

macro "scalar_facts " facts:ident : tactic => `(tactic| (
  repeat
    apply useFact $facts
    · stack_rhs
    clear $facts
    intro h $facts
  clear $facts))

macro "scalar_back " resume:ident : tactic => `(tactic| (
  apply $resume
  unfold Reentry
  refine ⟨rfl,rfl,?_⟩
  apply Exists.intro
  constructor
  · scalar_ready
  · scalar_arith))

def instruction (p : Program) (f : Frame) : Option Instr := do
  let proc ← p.procs[f.proc]?
  let block ← proc.blocks[f.pc]?
  pure block.instr

/- Dispatch only on a known machine instruction. The segment rules still
   check the actual pc and operands and produce the successor frames. -/
open Lean Meta Elab Tactic in
elab "scalar_next" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  unless goal.isAppOfArity ``From 3 do failure
  let args := goal.getAppArgs
  let op ← whnf (← mkAppM ``instruction #[args[0]!,args[1]!])
  unless op.isAppOf ``Option.some do failure
  let inst ← whnf op.appArg!
  if inst.isAppOf ``Instr.update then evalTactic (← `(tactic| stream_step))
  else if inst.isAppOf ``Instr.branch then evalTactic (← `(tactic| stream_branch))
  else failure

macro "scalar_loop " k:num : tactic => `(tactic| (
  refine whileLoop $k ⟨rfl,rfl⟩ rfl rfl rfl rfl ?_ ?_
  · apply Exists.intro
    scalar_ready
  simp only [AllScalars]
  iterate $k intro x
  intro old r ready
  obtain ⟨facts,rank,lo⟩ := ready
  apply useMeasure rank
  · stack_rhs
  intro hr
  clear rank
  subst r
  scalar_facts facts
  apply useGuard
  · stack_rhs
  · rfl
  constructor
  · intro take resume
    repeat' scalar_next
    all_goals scalar_back resume
  intro stop
  repeat' scalar_next
  all_goals stream_return))

/- Derive the scalar layout from the initialized machine, then require the
    kernel to check the normalized frame against the actual continuation. -/
open Lean Meta Elab Tactic in
elab "scalar_header" : tactic => withMainContext do
  let g ← getMainGoal
  let goal ← instantiateMVars (← g.getType)
  unless goal.isAppOfArity ``From 3 do throwError "expected an initialized frame"
  let args := goal.getAppArgs
  let pc ← whnf (← mkAppM ``Frame.pc #[args[1]!])
  let mut rest ← mkAppM ``Frame.locals #[args[1]!]
  let mut xs := #[]
  repeat
    rest ← whnf rest
    if rest.isAppOf ``List.nil then break
    unless rest.isAppOf ``List.cons do throwError "unknown register layout"
    let cell ← whnf rest.getAppArgs[1]!
    unless cell.isAppOf ``Option.some do throwError "uninitialized register"
    let val ← whnf cell.appArg!
    unless val.isAppOf ``List.cons do throwError "expected a scalar register"
    unless (← whnf val.appArg!).isAppOf ``List.nil do throwError "expected one scalar per slot"
    xs := xs.push val.getAppArgs[1]!
    rest := rest.appArg!
  let store ← mkAppM ``registers #[← mkListLit (mkConst ``Int) xs.toList]
  let frame ← whnf (← mkAppM ``plainFrame #[pc,store])
  replaceMainGoal [← g.change (mkAppN goal.getAppFn (args.set! 1 frame))]
  let k := Syntax.mkNumLit (toString xs.size)
  evalTactic (← `(tactic| scalar_loop $k))

open Lean Meta Elab Tactic in
elab "scalar_while" : tactic => do
  evalTactic (← `(tactic| stream_start 0))
  withMainContext do
    let goal ← instantiateMVars (← getMainTarget)
    let mut rest ← mkAppM ``Frame.locals #[goal.getAppArgs[1]!]
    repeat
      rest ← whnf rest
      if rest.isAppOf ``List.nil then break
      unless rest.isAppOf ``List.cons do throwError "unknown register layout"
      evalTactic (← `(tactic| scalar_init))
      rest := rest.appArg!
    evalTactic (← `(tactic| scalar_header))

end ORProof.Auto
run_cmd ORProof.audit `ORProof.Auto.useFact
run_cmd ORProof.audit `ORProof.Auto.useMeasure
run_cmd ORProof.audit `ORProof.Auto.useGuard
run_cmd ORProof.audit `ORProof.Auto.scalarInit
