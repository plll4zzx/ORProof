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

/- A four-way search tree. The key selects a path only. Comparisons use
   the complete name, including in subtrees where keys collide. -/
private inductive Index (α : Type) where
  | empty
  | node (name : String) (value : α) (a b c d : Index α)
  deriving Lean.ToExpr, DecidableEq

private def indexKey (s : String) := s.toList.foldl (fun a c => 131*a+c.toNat) 1

private def search {α : Type} (name : String) (key : Nat) : Index α → Option α
  | .empty => none
  | .node n v a b c d =>
    if n == name then some v
    else match key % 4 with
      | 0 => search name (key/4) a
      | 1 => search name (key/4) b
      | 2 => search name (key/4) c
      | _ => search name (key/4) d

private def Index.get? {α : Type} (t : Index α) (s : String) :=
  search s (indexKey s) t

private def put {α : Type} (name : String) (value : α) (key : Nat) : Index α → Index α
  | .empty => .node name value .empty .empty .empty .empty
  | .node n v a b c d =>
    if n == name then .node n value a b c d
    else match key % 4 with
      | 0 => .node n v (put name value (key/4) a) b c d
      | 1 => .node n v a (put name value (key/4) b) c d
      | 2 => .node n v a b (put name value (key/4) c) d
      | _ => .node n v a b c (put name value (key/4) d)

private def Index.add {α : Type} (t : Index α) (s : String) (v : α) :=
  put s v (indexKey s) t

private def Index.has {α : Type} (t : Index α) (s : String) := (t.get? s).isSome

structure Sections where
  direction : String
  rows : List Tokens
  cols : List Tokens
  rhs : List Tokens
  bounds : List Tokens
  deriving Lean.ToExpr, DecidableEq

structure Rules where
  names : Index Bool
  obj : String
  rules : List (String × String)
  deriving Lean.ToExpr, DecidableEq

structure Cols where
  matrix : List (String × Entries)
  integers : Index Bool
  columns : Index Bool
  marked : Bool
  deriving Lean.ToExpr, DecidableEq

structure Limits where
  lower : Index Int
  upper : Index Int
  integers : Index Bool
  deriving Lean.ToExpr, DecidableEq

/- A checkpoint contains the whole parser state, including the active set
   names and duplicate indexes. Only the final checkpoint may close it. -/
structure Parser (α β : Type) where
  start : α
  step : α → Tokens → Except String α
  finish : α → Except String β

def Parser.run {α β : Type} (p : Parser α β) (ls : List Tokens) : Except String β := do
  p.finish (← ls.foldlM p.step p.start)

inductive Phase where
  | name | sense | direction | header | rows | cols | rhs | bounds | done
  deriving Lean.ToExpr, DecidableEq

structure SectionState where
  phase : Phase
  data : Sections
  deriving Lean.ToExpr, DecidableEq

def sectionParser : Parser SectionState Sections where
  start := ⟨.name,⟨"minimize",[],[],[],[]⟩⟩
  step := fun st line => do
    let s := st.data
    match st.phase, line with
    | _, [] => return st
    | .name, ["NAME",_] => return ⟨.sense,s⟩
    | .sense, ["OBJSENSE"] => return ⟨.direction,s⟩
    | .direction, ["MAX"] => return ⟨.header,{s with direction := "maximize"}⟩
    | .direction, ["MIN"] => return ⟨.header,s⟩
    | .sense, ["ROWS"] | .header, ["ROWS"] => return ⟨.rows,s⟩
    | .rows, ["COLUMNS"] => return ⟨.cols,s⟩
    | .rows, _ => return ⟨.rows,{s with rows := line :: s.rows}⟩
    | .cols, ["RHS"] => return ⟨.rhs,s⟩
    | .cols, _ => return ⟨.cols,{s with cols := line :: s.cols}⟩
    | .rhs, ["BOUNDS"] => return ⟨.bounds,s⟩
    | .rhs, _ => return ⟨.rhs,{s with rhs := line :: s.rhs}⟩
    | .bounds, ["ENDATA"] => return ⟨.done,s⟩
    | .bounds, _ => return ⟨.bounds,{s with bounds := line :: s.bounds}⟩
    | .done, _ => throw "extra records"
    | _, _ => throw "expected NAME, optional OBJSENSE and ROWS"
  finish := fun st => do
    let .done := st.phase | throw "incomplete sections"
    let s := st.data
    return ⟨s.direction,s.rows.reverse,s.cols.reverse,s.rhs.reverse,s.bounds.reverse⟩

def sections := sectionParser.run

def ruleParser : Parser Rules Rules where
  start := ⟨.empty,"",[]⟩
  step := fun s row => do
    let [k,n] := row | throw "row declaration"
    if s.names.has n then throw "duplicate row"
    let names := s.names.add n true
    match k with
    | "N" =>
      if s.obj != "" then throw "multiple objectives"
      return ⟨names,n,s.rules⟩
    | "L" | "G" | "E" => return ⟨names,s.obj,(n,k) :: s.rules⟩
    | _ => throw "unsupported row type"
  finish := fun s => do
    if s.obj == "" then throw "missing objective"
    return {s with rules := s.rules.reverse}

def readRules := ruleParser.run

def addColumn (names : Index Bool) (st : Cols) (col : Tokens) : Except String Cols := do
    let mut matrix := st.matrix
    let mut integers := st.integers
    let mut columns := st.columns
    let mut marked := st.marked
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
    return ⟨matrix,integers,columns,marked⟩

def readCols (r : Rules) (cols : List Tokens) : Except String Cols :=
  cols.foldlM (addColumn r.names) ⟨[],.empty,.empty,false⟩

structure ValueState where
  values : Entries
  stored : Index Bool
  vec : String
  deriving Lean.ToExpr, DecidableEq

def valueParser (r : Rules) : Parser ValueState Entries where
  start := ⟨[],.empty,""⟩
  step := fun s line => do
    let names := r.names
    let mut values := s.values
    let mut stored := s.stored
    let vec := s.vec
    let set :: fields := line | throw "empty RHS"
    if vec != "" && vec != set then throw "multiple RHS"
    for (r,a) in ← pairs fields do
      unless names.has r && !(stored.has r) do throw "invalid RHS"
      stored := stored.add r true
      values := (r,a) :: values
    return ⟨values,stored,set⟩
  finish := fun s => .ok s.values

def readValues (r : Rules) := (valueParser r).run

structure LimitState where
  limits : Limits
  group : String
  deriving Lean.ToExpr, DecidableEq

def limitParser (c : Cols) : Parser LimitState Limits where
  start := ⟨⟨.empty,.empty,c.integers⟩,""⟩
  step := fun s line => do
    let columns := c.columns
    let mut integers := s.limits.integers
    let mut lower := s.limits.lower
    let mut upper := s.limits.upper
    let group := s.group
    let kind :: set :: x :: fields := line | throw "bound syntax"
    if group != "" && group != set then throw "multiple bound sets"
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
    return ⟨⟨lower,upper,integers⟩,set⟩
  finish := fun s => .ok s.limits

def readLimits (c : Cols) := (limitParser c).run

def makeLayout (s : Sections) (r : Rules) (c : Cols) (values : Entries) (b : Limits) :
    Except String Layout := do
  let ⟨lower,upper,integers⟩ := b
  let ordered := c.matrix.reverse
  let mut variables := []
  for (x, _) in ordered do
    unless integers.has x do throw "continuous column"
    let some hi := upper.get? x | throw "missing upper bound"
    let lo := (lower.get? x).getD 0
    if hi < lo then throw "inconsistent bounds"
    variables := (⟨x, lo, hi⟩ : Variable) :: variables
  return ⟨s.direction, variables.reverse, ordered, r.rules, values, r.obj⟩

def assemble (lines : List (List String)) : Except String Layout := do
  let s ← sections lines
  let r ← readRules s.rows
  let c ← readCols r s.cols
  if c.marked then throw "missing end marker"
  let v ← readValues r s.rhs
  let b ← readLimits c s.bounds
  makeLayout s r c v b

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
