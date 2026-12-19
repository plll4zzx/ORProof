import Std

/-! A first-order loop over an immutable vector of natural numbers.
    Both writes read the same old state. No default value for an invalid load. -/
namespace ORProof

structure State where
  i : Nat
  acc : Nat
  deriving Repr, DecidableEq

def start : State := ⟨0, 0⟩

inductive Expr where
  | lit (n : Nat)
  | cursor
  | acc
  | item
  | add (left right : Expr)
  deriving Repr, DecidableEq

def Expr.eval (xs : List Nat) (s : State) : Expr → Option Nat
  | .lit n => some n
  | .cursor => some s.i
  | .acc => some s.acc
  | .item => xs[s.i]?
  | .add a b => do
      let x ← a.eval xs s
      let y ← b.eval xs s
      return x + y

inductive Guard where
  | lt
  | le
  | never
  deriving Repr, DecidableEq

def Guard.test (g : Guard) (i n : Nat) : Bool :=
  match g with
  | .lt => i < n
  | .le => i ≤ n
  | .never => false

structure Program where
  guard : Guard
  cursor : Expr
  acc : Expr
  result : Expr
  deriving Repr, DecidableEq

inductive Contract where
  | sum
  | length
  deriving Repr, DecidableEq

def Contract.expected (c : Contract) (xs : List Nat) : Nat :=
  match c with
  | .sum => xs.sum
  | .length => xs.length

inductive Outcome where
  | next (s : State)
  | done (value : Nat)
  | fault
  deriving Repr, DecidableEq

def step (p : Program) (xs : List Nat) (s : State) : Outcome :=
  if p.guard.test s.i xs.length then
    match p.cursor.eval xs s, p.acc.eval xs s with
    | some i, some a => .next ⟨i, a⟩
    | _, _ => .fault
  else
    match p.result.eval xs s with
    | some v => .done v
    | none => .fault

/-- Fuel counts calls to step, including the final return. -/
def run (p : Program) (xs : List Nat) : Nat → State → Outcome
  | 0, s => .next s
  | fuel + 1, s =>
    match step p xs s with
    | .next t => run p xs fuel t
    | other => other

inductive Reach (p : Program) (xs : List Nat) : State → Prop where
  | init : Reach p xs start
  | advance {s t} : Reach p xs s → step p xs s = .next t → Reach p xs t

/-- The contract binds the program, the exit value and a uniform step bound. -/
def Correct (p : Program) (c : Contract) : Prop :=
  ∀ xs : List Nat, run p xs (xs.length + 1) start = .done (c.expected xs)

/-- Both cases are mandatory, including definedness at each reachable state. -/
structure Obligations (p : Program) (c : Contract) (xs : List Nat)
    (inv : State → Prop) (rank : State → Nat) : Prop where
  initial : inv start
  budget : rank start ≤ xs.length
  progress : ∀ s, inv s →
    step p xs s = .done (c.expected xs) ∨
    ∃ t, step p xs s = .next t ∧ inv t ∧ rank t < rank s

namespace Obligations

variable {p : Program} {c : Contract} {xs : List Nat}
    {inv : State → Prop} {rank : State → Nat}

theorem reachable (h : Obligations p c xs inv rank) {s : State}
    (r : Reach p xs s) : inv s := by
  induction r with
  | init => exact h.initial
  | advance prev edge ih =>
    rcases h.progress _ ih with done | ⟨t, move, ht, _⟩
    · rw [done] at edge
      contradiction
    · rw [move] at edge
      cases edge
      exact ht

theorem sound (h : Obligations p c xs inv rank) :
    run p xs (xs.length + 1) start = .done (c.expected xs) := by
  suffices ∀ fuel s, inv s → rank s < fuel →
      run p xs fuel s = .done (c.expected xs) from
    this _ _ h.initial (Nat.lt_succ_of_le h.budget)
  intro fuel
  induction fuel with
  | zero => intro s _ lt; exact False.elim (Nat.not_lt_zero _ lt)
  | succ fuel ih =>
    intro s hs lt
    rcases h.progress s hs with done | ⟨t, move, ht, smaller⟩
    · simp [run, done]
    · simp only [run, move]
      exact ih t ht (Nat.lt_of_lt_of_le smaller (Nat.le_of_lt_succ lt))

end Obligations
end ORProof
