/- An exact index of control obligations on a typed program and its one
   certified execution. A site can have zero visits. No universal-input
   termination or invariant theorem follows from an empty visit list. -/
namespace ORProof.SparseControl
open ORProof.StackMachine

structure Site where
  proc : Nat
  pc : Nat
  yes : Nat
  no : Nat
  invariants : Option Nat
  deriving DecidableEq

structure Visit where
  index : Nat
  proc : Nat
  pc : Nat
  depth : Nat
  taken : Bool
  target : Nat
  rank : Option Int
  deriving DecidableEq

def sites (p : Program) : List Site :=
  p.procs.zipIdx.flatMap fun (proc,i) =>
    proc.blocks.zipIdx.filterMap fun (b,j) =>
      match b.instr with
      | .branch _ => some ⟨i,j,b.next,b.alt,none⟩
      | .loop _ inv _ => some ⟨i,j,b.next,b.alt,some inv.length⟩
      | _ => none

-- Use the machine's evaluator and state before the step. Inspect both
-- successors of each site, including ones never taken by this execution.
def control (p : Program) (s t : State) (e : Event) (i : Nat) :
    Option (Option Visit) := do
  let f :: _ := s.stack | none
  let proc ← p.procs[f.proc]?
  let b ← proc.blocks[f.pc]?
  let work : Work := {event := {proc := f.proc,pc := f.pc,depth := s.stack.length}}
  let branch (test : Term) (rank : Option Int) : Option (Option Visit) := do
    let (v,_) ← value p f test work
    let taken := v != 0
    guard (e.taken = some taken ∧ e.rank = rank)
    guard (b.next < proc.blocks.length ∧ b.alt < proc.blocks.length)
    let g :: _ := t.stack | none
    guard (g.proc = f.proc ∧ g.pc = (if taken then b.next else b.alt))
    return some ⟨i,f.proc,f.pc,s.stack.length,taken,g.pc,rank⟩
  match b.instr with
  | .branch test => branch test none
  | .loop test inv measure =>
    let (_,w) ← validate p f inv none work
    let (r,_) ← value p f measure w
    guard (0 ≤ r)
    if let some prior := f.loops.lookup f.pc then guard (r < prior)
    branch test (some r)
  | _ => return none

def visits (p : Program) (s : State) (i : Nat) : List Event → Option (List Visit)
  | [] => some []
  | e :: es => do
    let (actual,t) ← step p s
    guard (actual = e)
    let item ← control p s t e i
    let rest ← visits p t (i+1) es
    return match item with
      | none => rest
      | some v => v :: rest

def inspect (p : Program) (r : Report) : Option (List Visit) :=
  start p >>= fun s => visits p s 0 r.events

def Covered (p : Program) (ss : List Site) (vs : List Visit) : Prop :=
  sites p = ss ∧ ∀ r, Certified p r → inspect p r = some vs

theorem bind {p : Program} {r : Report} {ss : List Site} {vs : List Visit}
    (run : Certified p r) (static : sites p = ss)
    (dynamic : inspect p r = some vs) : Covered p ss vs := by
  refine ⟨static,?_⟩
  intro other h
  rw [unique h run,dynamic]

end ORProof.SparseControl
