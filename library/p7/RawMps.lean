import ORProof.Mps

/- Kernel-reducible spelling of the integer MPS profile in ORProof.Mps.
   The independent elaborator proposes a Task. The raw text must reduce to
   that exact Task before the kernel can accept the final theorem. -/
namespace ORProof.RawMps
open ORProof.Semantics

private abbrev Tokens := List String
private abbrev Entries := List (String × Int)

private def digits (acc : Nat) : List Char → Except String Nat
  | [] => .ok acc
  | c::cs =>
    if 48 ≤ c.toNat && c.toNat ≤ 57 then digits (10*acc + (c.toNat-48)) cs
    else .error "invalid digit"

private def number (s : String) : Except String Int := do
  match s.toList with
  | [] | ['-'] => throw "empty integer"
  | '-'::cs => return -(Int.ofNat (← digits 0 cs))
  | cs => return Int.ofNat (← digits 0 cs)

private def fields (sep : Char) (acc : List Char) : List Char → List String
  | [] => [String.mk acc.reverse]
  | c::cs =>
    if c == sep then String.mk acc.reverse :: fields sep [] cs
    else fields sep (c::acc) cs

private def tokens (s : String) : Tokens :=
  (fields ' ' [] (s.toList.filter (· != '\r'))).filter (· != "")

private def pairs (xs : Tokens) : Except String Entries := do
  match xs with
  | [a, x] => return [(a, ← number x)]
  | [a, x, b, y] => return [(a, ← number x), (b, ← number y)]
  | _ => throw "expected one or two row/value pairs"

private def lookup (xs : Entries) (name : String) : Int :=
  (xs.lookup name).getD 0

private def takeSection (lines : List Tokens) (next : String) :
    Except String (List Tokens × List Tokens) := do
  let (chunk, rest) := lines.span (· != [next])
  if rest.isEmpty then throw s!"missing takeSection {next}"
  return (chunk, rest.drop 1)

private def header (lines : List Tokens) : Except String (String × List Tokens) := do
  match lines with
  | ["NAME", _] :: ["ROWS"] :: rest => return ("minimize", rest)
  | ["NAME", _] :: ["OBJSENSE"] :: ["MAX"] :: ["ROWS"] :: rest => return ("maximize", rest)
  | ["NAME", _] :: ["OBJSENSE"] :: ["MIN"] :: ["ROWS"] :: rest => return ("minimize", rest)
  | _ => throw "expected NAME, optional OBJSENSE and ROWS"

structure Layout where
  direction : String
  variables : List Variable
  columns : List (String × List (String × Int))
  rules : List (String × String)
  values : List (String × Int)
  objective : String

  deriving Lean.ToExpr, DecidableEq

def tokenize (raw : String) : List (List String) :=
  ((fields '\n' [] raw.toList).filter (fun s => s.toList.head? != some '*')).map tokens

/- The key includes a leading sentinel. In the ASCII profile each character
   contributes exactly seven bits. Store the full name to check lookups too. -/
private inductive Index (α : Type) where
  | empty
  | node (value : Option (String × α)) (even odd : Index α)

private def indexKey (s : String) := s.toList.foldl (fun a c => 128*a+c.toNat) 1

private def search {α : Type} (name : String) (key : Nat) : Index α → Option α
  | .empty => none
  | .node v l r =>
    if key == 1 then
      match v with
      | some (n,a) => if n == name then some a else none
      | none => none
    else if key%2 == 0 then search name (key/2) l else search name (key/2) r

private def Index.get? {α : Type} (t : Index α) (s : String) :=
  search s (indexKey s) t

private def put {α : Type} (name : String) (value : α) :
    Nat → Nat → Index α → Index α
  | 0,_,t => match t with
    | .empty => .node (some (name,value)) .empty .empty
    | .node _ l r => .node (some (name,value)) l r
  | n+1,k,t =>
    let v := match t with | .empty => none | .node v _ _ => v
    let l := match t with | .empty => Index.empty | .node _ l _ => l
    let r := match t with | .empty => Index.empty | .node _ _ r => r
    if k%2 == 0 then .node v (put name value n (k/2) l) r
    else .node v l (put name value n (k/2) r)

private def Index.add {α : Type} (t : Index α) (s : String) (v : α) :=
  put s v (7*s.toList.length) (indexKey s) t

private def Index.has {α : Type} (t : Index α) (s : String) := (t.get? s).isSome

def assemble (lines : List (List String)) : Except String Layout := do
  let (direction, body) ← header (lines.filter (!·.isEmpty))
  let (rows, body) ← takeSection body "COLUMNS"
  let (cols, body) ← takeSection body "RHS"
  let (rhs, body) ← takeSection body "BOUNDS"
  let (bounds, tail) ← takeSection body "ENDATA"
  unless tail.isEmpty do throw "extra records"
  let mut names : Index Bool := .empty
  let mut obj := ""
  let mut rules : List (String × String) := []
  for row in rows do
    let [k, n] := row | throw "row declaration"
    if names.has n then throw "duplicate row"
    names := names.add n true
    match k with
    | "N" => if obj == "" then obj := n else throw "multiple objectives"
    | "L" | "G" | "E" => rules := (n,k) :: rules
    | _ => throw "unsupported row type"
  if obj == "" then throw "missing objective"
  let mut matrix : List (String × Entries) := []
  let mut integers : Index Bool := .empty
  let mut columns : Index Bool := .empty
  let mut marked := false
  for col in cols do
    match col with
    | [_, "'MARKER'", "'INTORG'"] =>
      if marked then throw "nested marker"
      marked := true
    | [_, "'MARKER'", "'INTEND'"] =>
      unless marked do throw "unexpected end marker"
      marked := false
    | x :: fields =>
      if (matrix.head?.map Prod.fst) != some x then
        if columns.has x then throw "split column"
        columns := columns.add x true
        matrix := (x, []) :: matrix
        if marked then integers := integers.add x true
      unless integers.has x == marked do throw "mixed integrality"
      let mut es := (matrix.lookup x).getD []
      for (r, a) in ← pairs fields do
        unless names.has r && (es.lookup r).isNone do throw "invalid coefficient"
        es := (r,a) :: es
      matrix := (x, es) :: matrix.drop 1
    | _ => throw "empty column"
  if marked then throw "missing end marker"
  let mut values : Entries := []
  let mut stored : Index Bool := .empty
  let mut vec := ""
  for line in rhs do
    let set :: fields := line | throw "empty RHS"
    if vec != "" && vec != set then throw "multiple RHS"
    vec := set
    for (r,a) in ← pairs fields do
      unless names.has r && !(stored.has r) do throw "invalid RHS"
      stored := stored.add r true
      values := (r,a) :: values
  let mut lower : Index Int := .empty
  let mut upper : Index Int := .empty
  let mut group := ""
  for line in bounds do
    let kind :: set :: x :: fields := line | throw "bound syntax"
    if group != "" && group != set then throw "multiple bound sets"
    group := set
    if !columns.has x then throw "unknown variable"
    let v ← match kind, fields with
      | "BV", [] => pure 1
      | "LO", [s] | "UP", [s] | "FX", [s] => number s
      | _, _ => throw "unsupported bound"
    if kind == "BV" then integers := integers.add x true
    if kind != "UP" then
      if (lower.get? x).isSome then throw "repeated lower bound"
      lower := lower.add x (if kind == "BV" then 0 else v)
    if kind != "LO" then
      if (upper.get? x).isSome then throw "repeated upper bound"
      upper := upper.add x v
  let ordered := matrix.reverse
  let mut variables := []
  for (x, _) in ordered do
    unless integers.has x do throw "continuous column"
    let some hi := upper.get? x | throw "missing upper bound"
    let lo := (lower.get? x).getD 0
    if hi < lo then throw "inconsistent bounds"
    variables := (⟨x, lo, hi⟩ : Variable) :: variables
  return ⟨direction, variables.reverse, ordered, rules.reverse, values, obj⟩

def layout (raw : String) : Except String Layout :=
  assemble (tokenize raw)

def decode (raw : String) : Except String Task := do
  let ⟨direction,variables,ordered,rules,values,obj⟩ ← layout raw
  let coeff := fun n => ordered.map fun col => lookup col.2 n
  let constraints := rules.flatMap fun (name, k) =>
    let row := fun rule sense => (⟨rule, coeff name, sense, lookup values name⟩ : Row)
    if k == "E" then [row (name ++ "_le") "le", row (name ++ "_ge") "ge"]
    else [row name (if k == "G" then "ge" else "le")]
  return ⟨"orproof.fixed.v1", "mps", "fixed_all", "complete", "feasible",
          variables, [⟨"base", constraints⟩], direction, coeff obj, -(lookup values obj)⟩


/-- The input of a certificate is the actual sequence of ASCII byte values.
    CRLF and LF are accepted. No other control characters are data. -/
def decodeBytes (bs : List Nat) : Except String Task := do
  unless bs.all (fun n => n == 10 || n == 13 || (32 ≤ n && n ≤ 126)) do
    throw "expected ASCII MPS"
  let raw := String.mk (bs.map Char.ofNat)
  decode raw

end ORProof.RawMps
