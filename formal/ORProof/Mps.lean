import ORProof.Semantics

/- Independent decoder for the whitespace-separated, bounded integer MPS
   profile. The elaborator reads the original text, never Python's rows. -/
namespace ORProof.Mps
open Lean ORProof.Semantics

private abbrev Tokens := List String
private abbrev Entries := List (String × Int)

private def number (s : String) : Except String Int := do
  let some n := s.toInt? | throw s!"expected signed integer: {s}"
  return n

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

def decode (raw : String) : Except String Task := do
  let lines := ((raw.splitOn "\n").filter (!·.startsWith "*")).map fun s =>
    ((s.replace "\r" "").splitOn " ").filter (· != "")
  let (direction, body) ← header (lines.filter (!·.isEmpty))
  let (rows, body) ← takeSection body "COLUMNS"
  let (cols, body) ← takeSection body "RHS"
  let (rhs, body) ← takeSection body "BOUNDS"
  let (bounds, tail) ← takeSection body "ENDATA"
  unless tail.isEmpty do throw "extra records"
  let mut names : List String := []
  let mut obj := ""
  let mut rules : List (String × String) := []
  for row in rows do
    let [k, n] := row | throw "row declaration"
    if names.contains n then throw "duplicate row"
    names := n :: names
    match k with
    | "N" => if obj == "" then obj := n else throw "multiple objectives"
    | "L" | "G" | "E" => rules := (n,k) :: rules
    | _ => throw "unsupported row type"
  if obj == "" then throw "missing objective"
  let mut matrix : List (String × Entries) := []
  let mut integers : List String := []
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
        if matrix.lookup x |>.isSome then throw "split column"
        matrix := (x, []) :: matrix
        if marked then integers := x :: integers
      unless integers.contains x == marked do throw "mixed integrality"
      let mut es := (matrix.lookup x).getD []
      for (r, a) in ← pairs fields do
        unless names.contains r && (es.lookup r).isNone do throw "invalid coefficient"
        es := (r,a) :: es
      matrix := (x, es) :: matrix.drop 1
    | _ => throw "empty column"
  if marked then throw "missing end marker"
  let mut values : Entries := []
  let mut vec := ""
  for line in rhs do
    let set :: fields := line | throw "empty RHS"
    if vec != "" && vec != set then throw "multiple RHS"
    vec := set
    for (r,a) in ← pairs fields do
      unless names.contains r && (values.lookup r).isNone do throw "invalid RHS"
      values := (r,a) :: values
  let mut lower : Entries := []
  let mut upper : Entries := []
  let mut group := ""
  for line in bounds do
    let kind :: set :: x :: fields := line | throw "bound syntax"
    if group != "" && group != set then throw "multiple bound sets"
    group := set
    if (matrix.lookup x).isNone then throw "unknown variable"
    let v ← match kind, fields with
      | "BV", [] => pure 1
      | "LO", [s] | "UP", [s] | "FX", [s] => number s
      | _, _ => throw "unsupported bound"
    if kind == "BV" then integers := x :: integers
    if kind != "UP" then
      if (lower.lookup x).isSome then throw "repeated lower bound"
      lower := (x, if kind == "BV" then 0 else v) :: lower
    if kind != "LO" then
      if (upper.lookup x).isSome then throw "repeated upper bound"
      upper := (x,v) :: upper
  let ordered := matrix.reverse
  let mut variables := []
  for (x, _) in ordered do
    unless integers.contains x do throw "continuous column"
    let some hi := upper.lookup x | throw "missing upper bound"
    let lo := lookup lower x
    if hi < lo then throw "inconsistent bounds"
    variables := (⟨x, lo, hi⟩ : Variable) :: variables
  let coeff := fun n => ordered.map fun col => lookup col.2 n
  let constraints := rules.reverse.flatMap fun (name, k) =>
    let row := fun rule sense => (⟨rule, coeff name, sense, lookup values name⟩ : Row)
    if k == "E" then [row (name ++ "_le") "le", row (name ++ "_ge") "ge"]
    else [row name (if k == "G" then "ge" else "le")]
  return ⟨"orproof.fixed.v1", "mps", "fixed_all", "complete", "feasible",
          variables.reverse, [⟨"base", constraints⟩], direction, coeff obj, -(lookup values obj)⟩

elab "readMps " raw:str : term => do
  match decode raw.getString with
  | .ok t => return toExpr t
  | .error msg => throwError "invalid MPS: {msg}"

/-- Feasible witnesses do not require materializing the Cartesian product. -/
def inBounds : List Variable → Point → Bool
  | [], [] => true
  | v :: vs, x :: xs => decide (v.lo ≤ x) && decide (x ≤ v.hi) && inBounds vs xs
  | _, _ => false

theorem bounded (vs : List Variable) (p : Point) :
    inBounds vs p = true ↔ inside vs p := by
  induction vs generalizing p with
  | nil => cases p <;> simp [inBounds, inside]
  | cons v vs ih => cases p <;> simp [inBounds, inside, ih, and_assoc]

theorem checked (t : Task) (p : Point) (z : Int)
    (ok : valid t = true) (mem : inBounds t.variables p = true)
    (rows : safe t p = true) (value : cost t p = z) :
    Possible t p ∧ cost t p = z := ⟨⟨ok, (bounded _ _).mp mem, rows⟩, value⟩

end ORProof.Mps
