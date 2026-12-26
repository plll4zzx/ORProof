import Lean
import Std.Internal.Rat

/- Diagnostic replay of one sparse point. No optimizer, floating-point tolerance,
   external solver or proof of the decoder. Omitted solution coordinates are zero. -/
namespace ORProof.SparsePoint
open Std.Internal

abbrev Check := Except String
abbrev Map (α : Type) := Std.HashMap String α

def number (s : String) : Check Rat := do
  if s.length > 80 then throw "long numeral"
  let e := (s.toLower.splitOn "e")
  if e.length > 2 then throw "invalid exponent"
  if let [_,power] := e then
    let some n := (power.dropWhile (· == '+')).toInt? | throw "invalid exponent"
    if n.natAbs > 64 then throw "large exponent"
  let .ok (.num a) := Lean.Json.parse s | throw s!"invalid number {s}"
  return mkRat a.mantissa (10 ^ a.exponent)

def words (s : String) := (s.trim.splitOn " ").filter (!·.isEmpty)

def solution (text : String) : Check (Rat × Map Rat) := do
  let first :: rest := text.splitOn "\n" | throw "empty solution"
  let ["=obj=", raw] := words first | throw "missing objective"
  let mut point : Map Rat := {}
  for line in rest do
    if line.trim.isEmpty then continue
    let [key, v] := words line | throw "solution entry"
    if point.contains key then throw s!"duplicate coordinate {key}"
    point := point.insert key (← number v)
  return (← number raw, point)

def pairs : List String → Check (List (String × Rat))
  | [r,a] => do return [(r,← number a)]
  | [r,a,s,b] => do return [(r,← number a),(s,← number b)]
  | _ => throw "expected one or two row/value pairs"

def relation (kind : String) (lhs rhs : Rat) : Prop :=
  (kind = "E" ∧ lhs = rhs) ∨ (kind = "G" ∧ rhs ≤ lhs) ∨ (kind = "L" ∧ lhs ≤ rhs)

def satisfies (kind : String) (lhs rhs : Rat) : Bool :=
  (kind == "E" && decide (lhs = rhs)) || (kind == "G" && decide (rhs ≤ lhs)) ||
  (kind == "L" && decide (lhs ≤ rhs))

theorem reflects (kind : String) (lhs rhs : Rat) :
    satisfies kind lhs rhs = true ↔ relation kind lhs rhs := by
  simp [satisfies,relation,or_assoc]

def checkRows (xs : List (String × String)) (lhs rhs : Map Rat) : Bool :=
  xs.all fun (r,k) => satisfies k (lhs.getD r 0) (rhs.getD r 0)

theorem rowsReflect (xs : List (String × String)) (lhs rhs : Map Rat) :
    checkRows xs lhs rhs = true ↔
    ∀ p ∈ xs, relation p.2 (lhs.getD p.1 0) (rhs.getD p.1 0) := by
  simp [checkRows, List.all_eq_true, reflects]

def replay (model sol : String) (opening : Option (Nat × Nat)) : Check String := do
  let (claimed,x) ← solution sol
  let mut stage := "start"
  let mut rows : Map String := {}
  let mut lhs : Map Rat := {}
  let mut rhs : Map Rat := {}
  let mut columns : Map Bool := {}
  let mut previous := ""
  let mut seen : Std.HashSet String := {}
  let mut lower : Map Rat := {}
  let mut upper : Map Rat := {}
  let mut marked := false
  let mut obj := ""
  let mut group := ""
  let mut nnz := 0
  let mut prices : Map Rat := {}
  for line in model.splitOn "\n" do
    if line.trim.isEmpty then continue
    if line.contains '\t' then throw "expected space-separated MPS"
    let tokens := words line
    if !line.startsWith " " then
      match stage,tokens with
      | "start", ["NAME",_] => stage := "name"
      | "name", ["ROWS"] => stage := "rows"
      | "rows", ["COLUMNS"] => stage := "cols"
      | "cols", ["RHS"] =>
        if marked then throw "unclosed integer marker"
        stage := "rhs"
      | "rhs", ["BOUNDS"] =>
        group := ""
        stage := "bounds"
      | "bounds", ["ENDATA"] => stage := "end"
      | _,_ => throw s!"unexpected section in {stage}"
      continue
    match stage with
    | "rows" =>
      let [k,r] := tokens | throw "row declaration"
      if rows.contains r || !["E","G","L","N"].contains k then throw "invalid row"
      if k == "N" then
        if obj != "" then throw "multiple objectives"
        obj := r
      rows := rows.insert r k
    | "cols" =>
      let name :: entries := tokens | throw "column"
      if let ["'MARKER'",tag] := entries then
        if tag != (if marked then "'INTEND'" else "'INTORG'") then throw "integer marker"
        marked := !marked
        previous := ""
        continue
      if name != previous then
        if columns.contains name then throw "noncontiguous column"
        columns := columns.insert name marked
        previous := name
        seen := {}
      let value := x.getD name 0
      if marked && !value.isInt then throw s!"nonintegral {name} = {value}"
      for (r,a) in ← pairs entries do
        if !rows.contains r || seen.contains r then throw "unknown or duplicate coefficient"
        seen := seen.insert r
        lhs := lhs.insert r (lhs.getD r 0 + a * value)
        if r == obj then prices := prices.insert name a
        else if a != 0 then nnz := nnz + 1
    | "rhs" =>
      let key :: entries := tokens | throw "rhs"
      if group != "" && group != key then throw "multiple RHS"
      group := key
      for (r,a) in ← pairs entries do
        if !rows.contains r || rhs.contains r || r == obj then throw "unsupported RHS"
        rhs := rhs.insert r a
    | "bounds" =>
      let [kind,key,c,v] := tokens | throw "bound"
      if group != "" && group != key then throw "multiple bound groups"
      group := key
      if !columns.contains c then throw "unknown bound column"
      let val ← number v
      if kind == "UP" && !upper.contains c then upper := upper.insert c val
      else if kind == "LO" && !lower.contains c then lower := lower.insert c val
      else throw "unsupported or duplicate bound"
    | _ => throw "record outside section"
  if stage != "end" || obj == "" || columns.isEmpty then throw "incomplete MPS"
  for (c,_) in x do
    if !columns.contains c then throw s!"unknown coordinate {c}"
  for (c,integer) in columns do
    let value := x.getD c 0
    if integer && !upper.contains c then throw s!"missing integer upper bound {c}"
    if value < lower.getD c 0 then throw s!"lower bound {c}"
    if let some bound := upper[c]? then
      if bound < value then throw s!"upper bound {c}"
  let constraints := rows.toList.filter fun p => p.1 != obj
  if !checkRows constraints lhs rhs then
    for (r,k) in constraints do
      if !satisfies k (lhs.getD r 0) (rhs.getD r 0) then throw s!"row {r}"
    throw "row check failed"
  let cost := lhs.getD obj 0
  if cost != claimed then throw s!"objective {cost} != {claimed}"
  let mut extra := ""
  if let some (scale,k) := opening then
    if scale == 0 then throw "zero price scale"
    let mut slack := 0
    let mut count := 0
    let mut opened := 0
    for (c,integer) in columns do
      let price := prices.getD c 0 * mkRat (Int.ofNat scale) 1
      if integer then
        if lower.getD c 0 != 0 || upper[c]? != some 1 then throw s!"not binary {c}"
        if !price.isInt || price < 0 then throw s!"unsupported price {c}"
        count := count + 1
        if x.getD c 0 == 1 then opened := opened + 1
        slack := slack + (k - price.num.toNat)
      else if price != 0 then throw s!"nonzero continuous cost {c}"
    extra := s!" binary={count} opened={opened} scale={scale} threshold={k} deficit={slack}"
  return s!"point_checked rows={rows.size-1} columns={columns.size} nonzeros={nnz} objective={cost} optimality=open{extra}"

end ORProof.SparsePoint

def main (args : List String) : IO UInt32 := do
  let model::sol::options := args | throw (IO.userError "expected MPS and SOL paths")
  let opening ← match options with
    | [] => pure none
    | ["opening",s,k] => do
      let some scale := s.toNat? | throw (IO.userError "invalid scale")
      let some threshold := k.toNat? | throw (IO.userError "invalid threshold")
      pure (some (scale,threshold))
    | _ => throw (IO.userError "expected opening scale threshold")
  match ORProof.SparsePoint.replay (← IO.FS.readFile model) (← IO.FS.readFile sol) opening with
  | .ok result => IO.println result; return 0
  | .error msg => IO.eprintln msg; return 1
