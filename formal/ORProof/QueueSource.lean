import ORProof.Queue
import ORProof.SourceWitness

/- A source interpretation for single-frontier ORProof programs. The parser
   receives only the submitted text. Control edges are computed from the
   block structure, without a proposed policy, trace, or program counter. -/
namespace ORProof.QueueSource
open ORProof.Queue

private abbrev Tokens := List String
private abbrev Line := Nat × Tokens

private def word (c : Char) := c.isAlphanum || c == '_'

private def lex : Nat → List Char → Option Tokens
  | _, [] => some []
  | 0, _ => none
  | k+1, c :: cs => do
    if c == '#' then return []
    if c == ' ' then return ← lex k cs
    if word c then
      let (xs, rest) := cs.span word
      return String.mk (c :: xs) :: (← lex k rest)
    if (c == '<' || c == '=') && cs.head? == some '=' then
      return String.mk [c, '='] :: (← lex k cs.tail)
    guard (['(',')','<','+','-'].contains c)
    return String.mk [c] :: (← lex k cs)

private def tokenize (text : String) : Option (List Line) := do
  guard (SourceWitness.clean text)
  let mut acc := []
  for line in SourceWitness.lines text do
    let (spaces, chars) := line.data.span (· == ' ')
    let fields ← lex chars.length chars
    if !fields.isEmpty then acc := (spaces.length, fields) :: acc
  return acc.reverse

private inductive Value where
  | num (n : Num)
  | flag (g : Guard)

-- Use character recursion also for numerals so reduction needs no native parser.
private def numeral (t : String) : Option Nat := do
  guard (!t.data.isEmpty && t.data.all Char.isDigit)
  return t.data.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0

private def atom (q t : String) : Option Value := do
  if t == q then return .num .count
  if t == q ++ "_rank" then return .num .mass
  if t == q ++ "_left" then return .num .left
  if t == q ++ "_free" then return .num .width
  if t == q ++ "_first" then return .num .first
  if t == q ++ "_last" then return .num .last
  if t == q ++ "_closed" then return .flag .closed
  if t == q ++ "_found" then return .flag .found
  if t == q ++ "_empty" then return .flag .empty
  if t == q ++ "_prunable" then return .flag .prunable
  if t == q ++ "_bounded" then return .flag .bounded
  return .num (.lit (← numeral t))

private def combine : String → Value → Value → Option Value
  | "+", .num a, .num b => some (.num (.add a b))
  | "-", .num a, .num b => some (.num (.sub a b))
  | "<", .num a, .num b => some (.flag (.lt a b))
  | "<=", .num a, .num b => some (.flag (.le a b))
  | "==", .num a, .num b => some (.flag (.eq a b))
  | "and", .flag a, .flag b => some (.flag (.both a b))
  | "or", .flag a, .flag b => some (.flag (.either a b))
  | _, _, _ => none

private def precedence : String → Nat
  | "or" => 1
  | "and" => 2
  | "<" | "<=" | "==" => 3
  | "+" | "-" => 4
  | _ => 0

mutual
private def expr (q : String) (minPrec : Nat) : Nat → Tokens → Option (Value × Tokens)
  | 0, _ => none
  | _, [] => none
  | k+1, t :: ts => do
    if t == "(" then
      let (lhs, ")" :: rest) ← expr q 1 k ts | none
      return ← more q minPrec k lhs rest
    if t == "-" then
      let n :: rest := ts | none
      return ← more q minPrec k (.num (.lit (-Int.ofNat (← numeral n)))) rest
    more q minPrec k (← atom q t) ts

private def more (q : String) (minPrec : Nat) : Nat → Value → Tokens → Option (Value × Tokens)
  | _, lhs, [] => some (lhs, [])
  | 0, _, _ => none
  | k+1, lhs, op :: ts => do
    let p := precedence op
    if p < minPrec then return (lhs, op :: ts)
    let (rhs, rest) ← expr q (p+1) k ts
    more q minPrec k (← combine op lhs rhs) rest
end

private def value (q : String) (ts : Tokens) : Option Value := do
  let (v, []) ← expr q 1 (2 * ts.length + 1) ts | none
  return v

inductive Stmt where
  | skip
  | seq (a b : Stmt)
  | branch (g : Guard) (yes no : Stmt)
  | loop (g inv : Guard) (rank : Num) (body : Stmt)
  | focus (atIndex : Num)
  | split (axis : Num)
  | exclude | prune | visit | pause | finish

private def action (q : String) : Tokens → Option Stmt
  | ["exclude", x] => if x == q then some .exclude else none
  | ["prune", x] => if x == q then some .prune else none
  | ["visit", x] => if x == q then some .visit else none
  | ["suspend", x] => if x == q then some .pause else none
  | ["finish", x] => if x == q then some .finish else none
  | "focus" :: x :: "at" :: ts => do
    guard (x == q)
    let .num n ← value q ts | none
    return .focus n
  | "split" :: x :: "on" :: ts => do
    guard (x == q)
    let .num n ← value q ts | none
    return .split n
  | _ => none

private def block (q : String) (indent : Nat) :
    Nat → List Line → Option (Stmt × List Line)
  | 0, _ => none
  | _, [] => none
  | fuel+1, (i, ts) :: tail => do
    guard (i == indent)
    let child := fun (rows : List Line) => do
      let (j, _) :: _ := rows | none
      guard (i < j)
      block q j fuel rows
    let (first, rest) ← match ts with
      | "if" :: test => do
        let .flag g ← value q test | none
        let (yes, rest) ← child tail
        if let (j, ["else"]) :: rem := rest then
          if j == i then
            let (no, afterElse) ← child rem
            pure (Stmt.branch g yes no, afterElse)
          else pure (Stmt.branch g yes .skip, rest)
        else pure (Stmt.branch g yes .skip, rest)
      | "while" :: header => do
        let (test, _ :: moreFields) := header.span (· != "invariant") | none
        let (inv, _ :: rank) := moreFields.span (· != "decreases") | none
        let .flag g ← value q test | none
        let .flag a ← value q inv | none
        let .num r ← value q rank | none
        let (body, rest) ← child tail
        pure (Stmt.loop g a r body, rest)
      | _ => do pure (← action q ts, tail)
    if let (j, next) :: _ := rest then
      if j == i && next != ["else"] then
        let (last, remaining) ← block q i fuel rest
        return (.seq first last, remaining)
    return (first, rest)

def parse (text : String) : Option Stmt := do
  let (0, ["program","v1"]) :: (0, ["algorithm",alg,"(",")","implements",host]) ::
      (i, ["frontier",q]) :: body ← tokenize text | none
  guard (0 < i && SourceWitness.identifier alg && SourceWitness.identifier host &&
    SourceWitness.identifier q && !["true","false","invariant","decreases","or","and"].contains q)
  let (s, []) ← block q i body.length body | none
  return s

def Stmt.size : Stmt → Nat
  | .skip => 0
  | .seq a b => a.size + b.size
  | .branch _ yes no => 1 + yes.size + no.size
  | .loop _ _ _ body => 1 + body.size
  | _ => 1

/-- After the last statement every live path must explicitly stop. -/
def Stmt.stops : Stmt → Bool
  | .seq _ b => b.stops
  | .branch _ a b => a.stops && b.stops
  | .finish | .pause => true
  | _ => false

/-- Both arms target the same continuation. The loop body returns to the
    guard even when its final statement is itself a branch. -/
def Stmt.emit (pc exit : Nat) : Stmt → List Op
  | .skip => []
  | .seq a b => a.emit pc (pc+a.size) ++ b.emit (pc+a.size) exit
  | .branch g a b =>
    let start := pc+1+a.size
    .test g (pc+1) (if b.size == 0 then exit else start) ::
      (a.emit (pc+1) exit ++ b.emit start exit)
  | .loop g inv r body => .loop g inv r (pc+1) exit :: body.emit (pc+1) pc
  | .focus n => [.focus n exit]
  | .split n => [.split n exit]
  | .exclude => [.exclude exit]
  | .prune => [.prune exit]
  | .visit => [.visit exit]
  | .pause => [.pause]
  | .finish => [.finish]

theorem Stmt.length (s : Stmt) (pc exit : Nat) : (s.emit pc exit).length = s.size := by
  induction s generalizing pc exit <;> simp_all [emit, size] <;> omega

def read (text : String) : Option (List Op) := do
  let s ← parse text
  guard s.stops
  return .start 1 :: s.emit 1 (1 + s.size)

/-- With no configured step limit the runtime publishes zero, even when
    the proof uses a positive clock. This applies also in index and rank terms. -/
def noLimit : Num → Num
  | .left => .lit 0
  | .add a b => .add (noLimit a) (noLimit b)
  | .sub a b => .sub (noLimit a) (noLimit b)
  | n => n

def unbounded : Guard → Guard
  | .bounded => .lt (.lit 0) (.lit 0)
  | .lt a b => .lt (noLimit a) (noLimit b)
  | .le a b => .le (noLimit a) (noLimit b)
  | .eq a b => .eq (noLimit a) (noLimit b)
  | .both a b => .both (unbounded a) (unbounded b)
  | .either a b => .either (unbounded a) (unbounded b)
  | g => g

def decision : Op → Op
  | .test g yes no => .test (unbounded g) yes no
  | .loop g inv r yes no => .loop (unbounded g) (unbounded inv) (noLimit r) yes no
  | .focus i next => .focus (noLimit i) next
  | .split i next => .split (noLimit i) next
  | op => op

def interpret (text : String) : Option (List Op) :=
  (read text).map (List.map decision)

theorem decisionCode {text : String} {code : List Op} (h : read text = some code) :
    interpret text = some (code.map decision) := by
  rw [interpret, h]; rfl

end ORProof.QueueSource
