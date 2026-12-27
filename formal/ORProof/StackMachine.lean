import ORProof.Audit

/- Deterministic typed integer blocks. Each transition consumes one instruction.
   Calls save the continuation, caller locals, and the caller's loop ranks. -/
namespace ORProof.StackMachine

abbrev Cell := List Int
abbrev Store := List (Option Cell)
abbrev Read := Nat × Option Nat
inductive Payload where
  | scalar (value : Int)
  | vector (values : Cell)
  deriving DecidableEq, Lean.ToExpr

-- Preserve the report's distinction between a scalar and a singleton vector.
instance : Lean.FromJson Payload where
  fromJson? j := if j.getArr?.isOk then
    Payload.vector <$> Lean.fromJson? j
  else Payload.scalar <$> Lean.fromJson? j

abbrev Write := Nat × Option Nat × Payload

inductive Ref where
  | input (i : Nat)
  | slot (i : Nat)
  deriving Lean.ToExpr

inductive Op where
  | add | sub | mul | min | max | eq | lt | le | both | either
  deriving Lean.ToExpr

inductive Term where
  | num (x : Int)
  | load (r : Ref)
  | index (r : Ref) (pos : Term)
  | localVar (i : Nat)
  | result
  | bin (op : Op) (left right : Term)
  | sum (size body : Term)
  | maximum (size body empty : Term)
  | ceilDiv (numerator denominator : Term)
  deriving Lean.ToExpr

structure Update where
  slot : Nat
  pos : Option Term
  rhs : Term
  deriving Lean.ToExpr

inductive Instr where
  | choose (slot : Nat) (size test score : Term) (fallback : Bool)
  | init (slot : Nat) (vector : Bool) (size : Option Term) (value : Term)
  | update (writes : List Update)
  | branch (test : Term)
  | loop (test : Term) (invariants : List Term) (rank : Term)
  | check (test : Term)
  | phase (n : Nat)
  | call (slot target : Nat) (args : List Term) (recursive : Bool)
  | ret (value : Term)
  | finish (outputs : List Term)
  deriving Lean.ToExpr

structure Block where
  instr : Instr
  next : Nat
  alt : Nat
  deriving Lean.ToExpr

structure Proc where
  level : Nat
  slots : Nat
  params : List (Nat × Bool)
  pre : List Term
  post : List Term
  natural : Bool
  rank : Option Term
  entry : Nat
  blocks : List Block
  deriving Lean.ToExpr

structure Program where
  inputs : List Cell
  procs : List Proc
  deriving Lean.ToExpr

structure Frame where
  proc : Nat
  pc : Nat
  locals : Store
  target : Nat := 0
  rank : Option Int := none
  sizes : List (Nat × Nat) := []
  loops : List (Nat × Int) := []

structure Event where
  proc : Nat
  pc : Nat
  depth : Nat
  observations : List Read := []
  writes : List Write := []
  taken : Option Bool := none
  rank : Option Int := none
  result : Option Int := none
  phase : Option Nat := none
  deriving DecidableEq, Lean.FromJson, Lean.ToExpr

structure Counts where
  steps : Nat := 0
  reads : Nat := 0
  writes : Nat := 0
  comparisons : Nat := 0
  indexed : Nat := 0
  deriving DecidableEq, Lean.FromJson, Lean.ToExpr

def Counts.plus (x y : Counts) : Counts :=
  ⟨x.steps+y.steps,x.reads+y.reads,x.writes+y.writes,
   x.comparisons+y.comparisons,x.indexed+y.indexed⟩

abbrev Site := Nat × Nat × Nat
abbrev Histogram := List (Site × Nat)

/-- Sorted site counts. The site is (procedure, block, phase). -/
def tick (k : Site) (n : Nat) : Histogram → Histogram
  | [] => [(k,n)]
  | (a,m)::xs =>
    if a == k then (a,m+n)::xs
    else if k.1 < a.1 ∨ (k.1 = a.1 ∧ (k.2.1 < a.2.1 ∨
        (k.2.1 = a.2.1 ∧ k.2.2 < a.2.2))) then (k,n)::(a,m)::xs
    else (a,m)::tick k n xs

structure Account where
  total : Counts := {}
  phases : List Counts := List.replicate 6 {}
  calls : List Nat
  loops : Histogram := []
  sites : Histogram := []
  peakFrames : Nat := 0
  peakCells : Nat := 0
  deriving DecidableEq, Lean.FromJson, Lean.ToExpr

structure State where
  stack : List Frame
  phase : Nat := 3
  cells : Nat := 0
  account : Account
  answer : Option (List Cell) := none

structure Work where
  event : Event
  counts : Counts := {steps := 1}

abbrev Eval := StateT Work Option

def requireSome {α : Type} (a : Option α) : Eval α :=
  fun s => a.map fun v => (v,s)

def modifyCounts (f : Counts → Counts) : Eval Unit :=
  modify fun w => {w with counts := f w.counts}

def changeEvent (f : Event → Event) : Eval Unit :=
  modify fun w => {w with event := f w.event}

def put (env : Store) (i : Nat) (cell : Cell) : Eval Store := do
  guard (i < env.length)
  return env.set i (some cell)

def readCell (p : Program) (f : Frame) (r : Ref) (pos : Option Nat) : Eval Cell := do
  match r with
  | .input i =>
    let xs ← requireSome p.inputs[i]?
    changeEvent fun e => {e with observations := e.observations ++ [(i,pos)]}
    modifyCounts fun c => {c with reads := c.reads + if pos.isSome then 1 else xs.length}
    return xs
  | .slot i =>
    modifyCounts fun c => {c with reads := c.reads + 1}
    requireSome (f.locals[i]?.join)

def bit (v : Bool) : Int := if v then 1 else 0

def binary (op : Op) (a b : Int) : Int :=
  match op with
  | .add => a+b
  | .sub => a-b
  | .mul => a*b
  | .min => min a b
  | .max => max a b
  | .eq => bit (a == b)
  | .lt => bit (a < b)
  | .le => bit (a ≤ b)
  | .both => bit (a != 0 && b != 0)
  | .either => bit (a != 0 || b != 0)

def evalTerm (p : Program) (f : Frame) (result : Option Int) (bound : List Int) : Term → Eval Int
  | .num x => pure x
  | .load r => do
    let [x] ← readCell p f r none | failure
    return x
  | .index r t => do
    let i ← evalTerm p f result bound t
    guard (0 ≤ i)
    let xs ← readCell p f r (some i.toNat)
    requireSome xs[i.toNat]?
  | .localVar i => requireSome bound[i]?
  | .result => do
    modifyCounts fun c => {c with reads := c.reads+1}
    requireSome result
  | .bin op l r => do
    let a ← evalTerm p f result bound l
    match op with
    | .both => if a == 0 then return 0
    | .either => if a != 0 then return 1
    | .eq | .lt | .le | .min | .max =>
      modifyCounts fun c => {c with comparisons := c.comparisons+1}
    | _ => pure ()
    return binary op a (← evalTerm p f result bound r)
  | .sum size body => do
    let n ← evalTerm p f result bound size
    guard (0 ≤ n)
    (List.range n.toNat).foldlM (fun x (i : Nat) => do
      let y ← evalTerm p f result ((i : Int)::bound) body
      return x+y) 0
  | .maximum size body empty => do
    let n ← evalTerm p f result bound size
    guard (0 ≤ n)
    match n.toNat with
    | 0 => evalTerm p f result bound empty
    | k+1 =>
      -- The default is only an empty-domain result. Seed from the first
      -- item, even if every item is negative. Charge one comparison per
      -- remaining item, as in the source interpreter.
      modifyCounts fun c => {c with comparisons := c.comparisons + k}
      let first ← evalTerm p f result (0::bound) body
      (List.range k).foldlM (fun best i => do
        let y ← evalTerm p f result ((↑i+1)::bound) body
        return max best y) first
  | .ceilDiv numerator denominator => do
    let a ← evalTerm p f result bound numerator
    let b ← evalTerm p f result bound denominator
    guard (0 ≤ a ∧ 0 < b)
    return (a+b-1) / b

def value (p : Program) (f : Frame) (t : Term) := evalTerm p f none [] t

def cell (p : Program) (f : Frame) : Term → Eval Cell
  | .load r => readCell p f r none
  | t => do return [← value p f t]

def validate (p : Program) (f : Frame) (ts : List Term) (result : Option Int := none) : Eval Unit :=
  ts.forM fun t => do guard ((← evalTerm p f result [] t) != 0)

/-- Evaluate every address and right hand side in the pre-state. -/
def prepare (p : Program) (f : Frame) (u : Update) : Eval Write := do
  let pos ← u.pos.mapM fun t => do
    let i ← value p f t
    guard (0 ≤ i)
    return i.toNat
  if pos.isNone && (f.sizes.lookup u.slot).isSome then
    return (u.slot,none,.vector (← cell p f u.rhs))
  return (u.slot,pos,.scalar (← value p f u.rhs))

def commit (env : Store) (w : Write) : Eval Store := do
  let (i,pos,x) := w
  let xs ← requireSome (env[i]?.join)
  match pos,x with
  | none,.vector ys =>
    guard (xs.length == ys.length)
    modifyCounts fun c => {c with writes := c.writes+ys.length}
    put env i ys
  | none,.scalar a =>
    guard (xs.length == 1)
    modifyCounts fun c => {c with writes := c.writes+1}
    put env i [a]
  | some j,.scalar a =>
    guard (j < xs.length)
    modifyCounts fun c => {c with writes := c.writes+1, indexed := c.indexed+1}
    put env i (xs.set j a)
  | some _,.vector _ => failure

-- A whole-cell replacement overlaps every indexed write to that slot.
def disjoint (ws : List Write) : Bool :=
  ws.all fun w => w.2.1.isNone || ws.all fun v => v.1 != w.1 || v.2.1.isSome

def enter (p : Program) (target slot : Nat) (args : List Int) : Eval Frame := do
  let proc ← requireSome p.procs[target]?
  guard (args.length == proc.params.length)
  let env ← (proc.params.zip args).foldlM (fun env pair => do
    let ((i,natural),x) := pair
    guard (!natural || x ≥ 0)
    put env i [x]) (List.replicate proc.slots none)
  let f : Frame := {proc := target, pc := proc.entry, locals := env, target := slot}
  validate p f proc.pre
  let rank ← proc.rank.mapM (value p f)
  guard (rank.getD 0 ≥ 0)
  return {f with rank}

def back (s : State) (f : Frame) (rest : List Frame) : State :=
  {s with stack := f :: rest}

def perform (p : Program) (s : State) (f : Frame) (rest : List Frame)
    (proc : Proc) (b : Block) : Eval State := do
  let next := {f with pc := b.next}
  match b.instr with
  | .choose .. => failure -- Branching requires the explicit action contract in StackPaths.
  | .init i vec size rhs =>
    let xs ← match size with
      | none => cell p f rhs
      | some t => do
        let n ← value p f t
        guard (0 ≤ n)
        pure (List.replicate n.toNat (← value p f rhs))
    modifyCounts fun c => {c with writes := c.writes + xs.length}
    let locals ← put f.locals i xs
    if vec then
      let old := (f.sizes.lookup i).getD 0
      let sizes := (i,xs.length) :: f.sizes.filter (fun x => x.1 != i)
      return back {s with cells := s.cells-old+xs.length} {next with locals,sizes} rest
    guard (xs.length == 1)
    return back s {next with locals} rest
  | .update ws =>
    let writes ← ws.mapM (prepare p f)
    guard (writes.map (fun w => (w.1,w.2.1))).Nodup
    guard (disjoint writes)
    changeEvent fun e => {e with writes}
    let locals ← writes.foldlM commit f.locals
    return back s {next with locals} rest
  | .branch test =>
    let taken := (← value p f test) != 0
    changeEvent fun e => {e with taken := some taken}
    return back s {f with pc := if taken then b.next else b.alt} rest
  | .loop test inv measure =>
    validate p f inv
    let r ← value p f measure
    guard (0 ≤ r)
    if let some before := f.loops.lookup f.pc then guard (r < before)
    let taken := (← value p f test) != 0
    changeEvent fun e => {e with rank := some r, taken := some taken}
    let outside := f.loops.filter (fun x => x.1 != f.pc)
    let loops := if taken then (f.pc,r)::outside else outside
    return back s {f with loops, pc := if taken then b.next else b.alt} rest
  | .check test =>
    validate p f [test]
    return back s next rest
  | .phase phase =>
    guard (phase < 6)
    changeEvent fun e => {e with phase := some phase}
    return back {s with phase} next rest
  | .call slot target args recursive =>
    let child ← enter p target slot (← args.mapM (value p f))
    let callee ← requireSome p.procs[target]?
    if recursive then
      guard (callee.level == proc.level)
      let x ← requireSome child.rank
      let y ← requireSome f.rank
      guard (x < y)
    else guard (callee.level < proc.level)
    let n ← requireSome s.account.calls[target]?
    let account := {s.account with calls := s.account.calls.set target (n+1)}
    return {s with account, stack := child :: next :: rest}
  | .ret rhs =>
    let caller :: outer := rest | failure
    let result ← value p f rhs
    guard (!proc.natural || result ≥ 0)
    validate p f proc.post (some result)
    changeEvent fun e => {e with result := some result}
    let locals ← put caller.locals f.target [result]
    modifyCounts fun c => {c with writes := c.writes+1}
    let cells := s.cells - (f.sizes.map Prod.snd).sum
    return back {s with cells} {caller with locals} outer
  | .finish terms =>
    guard rest.isEmpty
    let answer ← terms.mapM (cell p f)
    return {s with stack := [], answer := some answer}

def start (p : Program) : Option State := do
  let proc ← p.procs[0]?
  guard (proc.params.isEmpty && proc.pre.isEmpty && proc.rank.isNone)
  let f : Frame := {proc := 0, pc := proc.entry, locals := List.replicate proc.slots none}
  let calls := (List.replicate p.procs.length 0).set 0 1
  return {stack := [f], account := {calls}}

def charge (t : State) (w : Work) : Option State := do
  let depth := w.event.depth
  let old ← t.account.phases[t.phase]?
  let phases := t.account.phases.set t.phase (old.plus w.counts)
  let loops := if w.event.rank.isSome && w.event.taken == some true then
    tick (w.event.proc,w.event.pc,0) 1 t.account.loops else t.account.loops
  let sites := if w.counts.indexed == 0 then t.account.sites else
    tick (w.event.proc,w.event.pc,t.phase) w.counts.indexed t.account.sites
  let account := {t.account with
    phases, loops, sites, total := t.account.total.plus w.counts
    peakFrames := max depth t.account.peakFrames, peakCells := max t.cells t.account.peakCells}
  return {t with account}

def step (p : Program) (s : State) : Option (Event × State) := do
  let f :: rest := s.stack | none
  let proc ← p.procs[f.proc]?
  let b ← proc.blocks[f.pc]?
  let depth := s.stack.length
  let (t,w) ← perform p s f rest proc b {event := {proc := f.proc,pc := f.pc,depth}}
  return (w.event, ← charge t w)

structure Report where
  events : List Event
  answer : List Cell
  account : Account
  deriving Lean.FromJson, Lean.ToExpr

def replay (p : Program) (s : State) : List Event → Option State
  | [] => some s
  | e :: es => do
    let (actual,t) ← step p s
    guard (actual = e)
    replay p t es

def Result (s : State) (r : Report) : Prop :=
  s.stack = [] ∧ s.answer = some r.answer ∧ s.account = r.account

def check (p : Program) (r : Report) : Bool :=
  match start p >>= fun s => replay p s r.events with
  | none => false
  | some s => s.stack.isEmpty && decide (s.answer = some r.answer ∧ s.account = r.account)

inductive Runs (p : Program) : State → List Event → State → Prop where
  | nil (s) : Runs p s [] s
  | cons {s e t es u} (edge : step p s = some (e,t)) (tail : Runs p t es u) :
      Runs p s (e::es) u

theorem replay_iff (p : Program) (s : State) (es : List Event) (u : State) :
    replay p s es = some u ↔ Runs p s es u := by
  induction es generalizing s with
  | nil => exact ⟨fun h => by cases Option.some.inj h; exact .nil _, fun h => by cases h; rfl⟩
  | cons e es ih =>
    constructor
    · intro h
      cases edge : step p s with
      | none => simp [replay,edge] at h
      | some pair =>
        obtain ⟨a,t⟩ := pair
        by_cases same : a = e
        · subst a
          exact .cons edge ((ih t).mp (by simpa [replay,edge,guard] using h))
        · simp [replay,edge,guard,same] at h; contradiction
    · intro h
      cases h with
      | cons edge tail =>
        simp [replay,edge,guard,ih,tail]

def Certified (p : Program) (r : Report) :=
  ∃ s u, start p = some s ∧ Runs p s r.events u ∧ Result u r

theorem exact (p : Program) (r : Report) : check p r = true ↔ Certified p r := by
  unfold check Certified Result
  simp only [← replay_iff]
  cases start p with
  | none => simp
  | some s =>
    cases h : replay p s r.events with
    | none => simp [h]
    | some t => simp [h, List.isEmpty_iff, and_assoc]

open Lean in
elab "readStackReport " raw:str : term => do
  match Json.parse raw.getString >>= (fromJson? (α := Report)) with
  | .ok v => return toExpr v
  | .error e => throwError e

theorem final_no_step (p : Program) (s : State) (done : s.stack = []) : step p s = none := by
  simp [step,done]

/-- A completed trace has no second branch, extra suffix, or shorter completion. -/
theorem deterministic {p : Program} {s u v : State} {es fs : List Event}
    (left : Runs p s es u) (right : Runs p s fs v)
    (endL : u.stack = []) (endR : v.stack = []) : es = fs ∧ u = v := by
  induction left generalizing fs with
  | nil =>
    cases right with
    | nil => exact ⟨rfl,rfl⟩
    | cons edge _ => rw [final_no_step _ _ endL] at edge; contradiction
  | cons e _ ih =>
    cases right with
    | nil => rw [final_no_step _ _ endR] at e; contradiction
    | cons f tail =>
      rw [e] at f
      cases Option.some.inj f
      obtain ⟨rfl,eq⟩ := ih tail endL
      exact ⟨rfl,eq⟩

theorem unique {p : Program} {a b : Report}
    (ha : Certified p a) (hb : Certified p b) : a = b := by
  obtain ⟨s,u,hs,run,done,answer,cost⟩ := ha
  obtain ⟨t,v,ht,other,stop,output,bill⟩ := hb
  rw [hs] at ht
  cases Option.some.inj ht
  obtain ⟨events,rfl⟩ := deterministic run other done stop
  rw [answer] at output
  rw [cost] at bill
  have := Option.some.inj output
  cases a
  cases b
  simp_all

end ORProof.StackMachine
