import ORProof.StackDecode
import ORProof.StackPaths
import ORProof.Indexed
import ORProof.Expected

/- Elaborate a proposition directly from the original problem and contract.
   No identifier or expression text from JSON is parsed as Lean syntax. Names
   resolve to numbered binders, operators are fixed and numerals reprinted. -/
namespace ORProof.FamilySource
open Lean

def sumI : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => sumI n f + f n

/-- A default of zero is returned only when there are no items. -/
def maxI : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | 1, f => f 0
  | k+2, f => max (maxI (k+1) f) (f (k+1))

private abbrev Read := Except String

private structure Var where
  key : String
  id : String
  base : String
  dim : Option Json
  bounds : Option (Int × Int)

private def items (j : Json) : Read (List Json) := fromJson? j

private def fields (j : Json) : Read (List (String × Json)) := do
  return ((← j.getObj?).fold (fun acc k v => (k,v)::acc) []).reverse

private def readVars (raw : Json) (decision : Bool) : Read (List Var) := do
  let mut vars := []
  for (k,d) in ← fields raw do
    let ty ← if decision then d.getObjVal? "type" else pure d
    let (base, dim) ← match ty with
      | .str s => pure (s, none)
      | .arr #[.str "Vec", n, .str s] => pure (s,some n)
      | _ => throw "invalid declaration"
    unless base == "Nat" || base == "Int" do throw "non-integer declaration"
    let mut limits := none
    if decision then
      let [lo,hi] ← d.getObjValAs? (List Int) "domain" | throw "decision interval"
      unless lo ≤ hi && (base == "Int" || lo ≥ 0) do throw "empty or negative domain"
      limits := some (lo,hi)
    vars := vars ++ [Var.mk k "" base dim limits]
  if !decision then
    vars := vars.filter (·.dim.isNone) ++ vars.filter (·.dim.isSome)
  return vars.zipIdx.map fun (v,i) => {v with id := (if decision then "x" else "p") ++ toString i}

private def findVar (env : List Var) (key : String) : Read Var := do
  let some v := env.find? (·.key == key) | throw "unbound name"
  return v

private def num (i : Int) (base : String) := s!"({i} : {base})"

private def size (env : List Var) (dim : Json) : Read String := do
  if let .str key := dim then
    let v ← findVar env key
    unless v.dim.isNone && v.base == "Nat" && v.bounds.isNone do throw "non-parameter extent"
    return v.id
  return num (← dim.getNat?) "Nat"

private def asInt (body ty : String) :=
  if ty == "Nat" then s!"(Int.ofNat {body})" else body

private def cells (params vars : List Var) : Read String := do
  let xs ← vars.mapM fun v => do
    if let some dim := v.dim then
      let n ← size params dim
      let value := asInt s!"({v.id} i.val)" v.base
      return s!"(List.ofFn (fun i : Fin {n} => {value}))"
    return s!"[{asInt v.id v.base}]"
  return "[" ++ String.intercalate ", " xs ++ "]"

private def quant (kind : String) (vars : List Var) :=
  if vars.isEmpty then "" else
  let names := vars.map fun v =>
    let ty := if v.dim.isSome then "Nat → " ++ v.base else v.base
    s!"({v.id} : {ty})"
  kind ++ " " ++ String.intercalate " " names ++ ", "

private abbrev Scope := List (String × String × Json)

/-- Indirect reads through parameter vectors produce obligations on the
    input. They must be proved before any decision can be assessed. -/
private abbrev Render := StateT (List String) Read

private def term (env : List Var) (scope : Scope) : Nat → Json → Render (String × String)
  | 0, _ => throw "expression too deep"
  | fuel+1, raw => do
    match raw with
    | .bool b => return (if b then "True" else "False","Bool")
    | .num _ =>
      let i ← raw.getInt?
      let ty := if i < 0 then "Int" else "Nat"
      return (num i ty,ty)
    | .str key =>
      if let some (_,id,_) := scope.find? (·.1 == key) then return (id,"Nat")
      let v ← findVar env key
      unless v.dim.isNone do throw "unindexed vector"
      return (v.id,v.base)
    | .arr #[.str "at", .str key, .str pos] =>
      unless scope.all (·.1 != key) do throw "shadowed vector"
      let v ← findVar env key
      let some (_,id,axis) := scope.find? (·.1 == pos) | throw "unbounded index"
      unless v.dim == some axis do throw "mismatched vector axis"
      return (s!"({v.id} {id})", v.base)
    | .arr #[.str "at", .str key, .arr #[.str "at", .str index, .str pos]] =>
      unless scope.all (fun v => v.1 != key && v.1 != index) do throw "shadowed vector"
      let v ← findVar env key
      let some axis := v.dim | throw "expected vector"
      let idx ← findVar env index
      let some (_,id,dim) := scope.find? (·.1 == pos) | throw "unbounded indirect index"
      unless idx.bounds.isNone && idx.base == "Nat" && idx.dim == some dim do
        throw "expected dimension-matched Nat input index"
      let n ← size env dim
      let limit ← size env axis
      modify fun checks => checks ++ [s!"(∀ i : Nat, i < {n} → {idx.id} i < {limit})"]
      return (s!"({v.id} ({idx.id} {id}))",v.base)
    | .arr #[.str "sum", .str name, dim, body]
    | .arr #[.str "maximum", .str name, dim, body, _] =>
      if let .str k := dim then
        unless scope.all (·.1 != k) do throw "shadowed extent"
      let n ← size env dim
      let id := "j" ++ toString scope.length
      let (arg,kind) ← term env ((name,id,dim)::scope) fuel body
      if let .arr #[.str "maximum", _, _, _, empty] := raw then
        unless kind != "Bool" && empty == toJson (0 : Nat) do throw "expected integer maximum with empty zero"
        if kind == "Int" then
          return (s!"(ORProof.FamilySource.maxI {n} (fun {id} : Nat => {arg}))",kind)
        return (s!"(ORProof.Indexed.peak {n} (fun {id} : Nat => {arg}))",kind)
      unless kind != "Bool" do throw "boolean sum"
      let fn := if kind == "Nat" then "ORProof.Indexed.sumN" else "ORProof.FamilySource.sumI"
      return (s!"({fn} {n} (fun {id} : Nat => {arg}))",kind)
    | .arr #[.str op,a,b] =>
      let (x,t) ← term env scope fuel a
      let (y,u) ← term env scope fuel b
      if op == "and" || op == "or" then
        unless t == "Bool" && u == "Bool" do throw "non-boolean operand"
        return (if op == "and" then s!"({x} ∧ {y})" else s!"({x} ∨ {y})","Bool")
      unless t != "Bool" && u != "Bool" do throw "non-numeric operand"
      let signed := t == "Int" || u == "Int" || op == "-"
      let ty := if signed then "Int" else "Nat"
      let l := if signed then asInt x t else x
      let r := if signed then asInt y u else y
      match op with
      | "ceil_div" =>
        let d ← b.getNat?
        unless !signed && d > 0 do throw "expected Nat ceiling with positive literal divisor"
        return (s!"(({x} + ({d-1} : Nat)) / {y})","Nat")
      | "+" => return (s!"({l} + {r})",ty)
      | "-" => return (s!"({l} - {r})",ty)
      | "*" => return (s!"({l} * {r})",ty)
      | "min" => return (s!"(min {l} {r})",ty)
      | "max" => return (s!"(max {l} {r})",ty)
      | "<" => return (s!"({l} < {r})","Bool")
      | "<=" => return (s!"({l} ≤ {r})","Bool")
      | "==" => return (s!"({l} = {r})","Bool")
      | _ => throw "unsupported operator"
    | _ => throw "invalid expression"

private def conditions (env : List Var) (raw : Json) : Render (List String) := do
  (← items raw).mapM fun a => do
    let (text,ty) ← term env [] 128 a
    unless ty == "Bool" do throw "non-boolean condition"
    return text

private def decision (model : Json) (params vars : List Var) : Render (String × String × String) := do
  let limits ← vars.mapM fun v => do
    let some (lo,hi) := v.bounds | throw "missing bounds"
    let l := num lo v.base
    let h := num hi v.base
    if let some axis := v.dim then
      let n ← size params axis
      return s!"(∀ i : Nat, i < {n} → {l} ≤ {v.id} i ∧ {v.id} i ≤ {h})"
    return s!"({l} ≤ {v.id} ∧ {v.id} ≤ {h})"
  let env := params ++ vars
  let cs ← conditions env (← model.getObjVal? "constraints")
  let (obj,ty) ← term env [] 128 (← model.getObjVal? "objective")
  unless ty != "Bool" do throw "non-numeric objective"
  return ("(" ++ String.intercalate " ∧ " (limits ++ cs) ++ ")", obj, ty)

/-- Stack decoding preserves positional cells. Check their names before
    erasing them, including the return blocks not visited on this run. -/
private def layout (keys : Json) (params vars : List Var) (branch : Bool) : Read Unit := do
  unless (← keys.getObjValAs? (List String) "parameters") == params.map Var.key do
    throw "parameter order"
  let procs ← items (← keys.getObjVal? "procedures")
  if procs.isEmpty then throw "missing entry"
  for (proc,i) in procs.zipIdx do
    let [_,_,result,_,_,_,_,blocks,_] ← items proc | throw "malformed procedure"
    unless (result == .null) == (i == 0) do throw "main result type"
    for b in ← items blocks do
      let [tag,raw,_,_] ← items b | throw "bad block"
      if !branch && tag == .str "choose" then throw "non-deterministic instruction"
      if i == 0 && tag == .str "return" then
        let outputs ← (← items raw).mapM fun pair => do
          let [.str key,_] ← items pair | throw "decision name"
          pure key
        unless outputs == vars.map Var.key do throw "decision order"

private def factor (raw : Json) : Read (Nat × Nat) := do
  let (n,d) ← match raw with
    | .num _ => pure (← raw.getInt?, (1 : Int))
    | _ => do
      let [("rat",pair)] ← fields raw | throw "ratio guarantee amount"
      let [n,d] ← items pair | throw "ratio guarantee fraction"
      pure (← n.getInt?, ← d.getInt?)
  unless d != 0 && (n < 0) == (d < 0) && n.natAbs ≥ d.natAbs do
    throw "ratio guarantee requires a factor ≥ 1"
  let g := Nat.gcd n.natAbs d.natAbs
  return (n.natAbs / g, d.natAbs / g)

private def quality (goal : Json) (params : List Var) (universal cost other ty dir : String) :
    Read String := do
  unless dir == "minimize" || dir == "maximize" do throw "invalid direction"
  let minimize := dir == "minimize"
  if goal == Json.mkObj [("kind",.str "optimal")] then
    return universal ++ (if minimize then s!"{cost} ≤ {other}" else s!"{other} ≤ {cost}")
  let ref ← goal.getObjValAs? String "reference"
  let (p,q) ← factor (← goal.getObjVal? "amount")
  let actual := asInt cost ty
  let rival := asInt other ty
  let compare := fun b => if minimize then s!"{q} * {actual} ≤ {p} * {b}"
                          else s!"{q} * {b} ≤ {p} * {actual}"
  let domain := universal ++ s!"0 ≤ {rival} ∧ "
  if ref == "optimum" && (← fields goal).length == 3 then
    return domain ++ compare rival
  unless ref == (if minimize then "lower" else "upper") && (← fields goal).length == 4 do
    throw "invalid guarantee reference"
  let ((body,base),checks) ← (term params [] 128 (← goal.getObjVal? "bound")).run []
  unless checks.isEmpty do throw "indirect guarantee bound"
  if base == "Bool" then throw "non-numeric guarantee bound"
  let b := asInt body base
  let valid := if minimize then s!"{b} ≤ {rival}" else s!"{rival} ≤ {b}"
  return s!"0 ≤ {b} ∧ ({domain}{valid}) ∧ {compare b}"

private def formula (model contract keys : Json) (requested : String) (branch : Bool) : Read String := do
  unless (← model.getObjVal? "schema") == .str "orproof.problem.v1" &&
    (← contract.getObjVal? "schema") == .str "orproof.contract.v1" &&
    (← contract.getObjVal? "actions") == .str "all" && (← contract.getObjVal? "steps") == .null do
    throw "expected an unbounded all-action guarantee"
  let [goal] ← items (← contract.getObjVal? "guarantees") | throw "expected one guarantee"
  let ratio := (← goal.getObjVal? "kind") == .str "ratio"
  unless ratio || goal == Json.mkObj [("kind",.str "optimal")] do throw "unsupported guarantee"
  let scope ← contract.getObjValAs? String "scope"
  let stop ← contract.getObjValAs? String "stop"
  unless scope == requested && ((scope == "instance" && stop == (if ratio then "solution" else "decision")) ||
      (scope == "family" && stop == "solution")) do
    throw "unsupported contract scope"
  let params ← readVars (← model.getObjVal? "params") false
  let xs ← readVars (← model.getObjVal? "decisions") true
  unless !xs.isEmpty && xs.all (fun x => params.all (·.key != x.key)) do throw "decision domain"
  layout keys params xs branch
  let ys := xs.zipIdx.map fun (v,i) => {v with id := "y" ++ toString i}
  let (assumptions,early) ← (conditions params (← model.getObjVal? "assumptions")).run []
  unless early.isEmpty do throw "indirect input assumption"
  let ((ok,cost,ty),checks) ← (decision model params xs).run []
  let ((valid,other,_),rivalChecks) ← (decision model params ys).run []
  unless checks == rivalChecks do throw "decision-dependent access"
  let safe := String.join (checks.map (· ++ " ∧ "))
  let compare ← quality goal params (quant "∀" ys ++ s!"{valid} → ") cost other ty
    (← model.getObjValAs? String "direction")
  let args ← cells params params
  let answer ← cells params xs
  let pre := String.join (assumptions.map (· ++ " → "))
  let initialPart := quant "∀" params ++ pre ++ safe ++ s!"let m : Program := ⟨{args}, submitted.procs⟩; "
  let result := quant "∃" xs ++ s!"r.answer = {answer} ∧ {ok} ∧ ({compare})"
  if branch then
    return initialPart ++ "∃ s, start m = some s ∧ (∃ d, ORProof.StackPaths.Closed m true d s) ∧ " ++
      "(∃ r, ORProof.StackPaths.Walk m true s r) ∧ ∀ r, ORProof.StackPaths.Walk m true s r → " ++ result
  return initialPart ++ "∃ r : Report, check m r = true ∧ (" ++ result ++
    ") ∧ ∀ s : Report, check m s = true → r = s"

private def elaborateGoal (problem contract keys requested : String) (branch : Bool) :
    Elab.Term.TermElabM Expr := do
  let parse := do
    formula (← Json.parse problem) (← Json.parse contract) (← Json.parse keys) requested branch
  let .ok source := parse | throwError "invalid family goal: {repr parse}"
  let .ok stx := Parser.runParserCategory (← getEnv) `term source | throwError "invalid generated goal"
  Elab.Term.elabTerm stx (some (mkSort .zero))

elab "readFamilyGoal " problem:str contract:str keys:str requested:str : term =>
  elaborateGoal problem.getString contract.getString keys.getString requested.getString false

elab "readBranchGoal " problem:str contract:str keys:str requested:str : term =>
  elaborateGoal problem.getString contract.getString keys.getString requested.getString true

/-- A direct decision contract with no dependency on a particular executable.
    Keep feasibility, the signed objective and comparison with every feasible
    rival separate. No unproved precondition may be silently discarded. -/
private def direct (model contract keys : Json) : Read String := do
  let goal := Json.mkObj [("kind", .str "optimal")]
  unless contract == Json.mkObj [("schema", .str "orproof.contract.v1"),
    ("scope", .str "instance"), ("stop", .str "decision"), ("actions", .str "all"),
    ("steps", .null), ("guarantees", .arr #[goal])] do throw "expected direct decision contract"
  unless (← model.getObjVal? "schema") == .str "orproof.problem.v1" &&
      (← model.getObjVal? "assumptions") == .arr #[] do throw "expected unconditional problem"
  let ps ← readVars (← model.getObjVal? "params") false
  let xs ← readVars (← model.getObjVal? "decisions") true
  unless !xs.isEmpty && xs.all (fun x => ps.all (·.key != x.key)) &&
      keys == toJson [ps.map Var.key, xs.map Var.key] do throw "decision binder order"
  let ys := xs.zipIdx.map fun (v,i) => {v with id := "y" ++ toString i}
  let ((ok,cost,ty),checks) ← (decision model ps xs).run []
  let ((valid,other,_),rival) ← (decision model ps ys).run []
  unless checks.isEmpty && rival.isEmpty do throw "unresolved indirect reads"
  let compare ← quality goal ps (quant "∀" ys ++ s!"{valid} → ") cost other ty
    (← model.getObjValAs? String "direction")
  let binders := (quant "fun" (ps ++ xs)).dropRight 2
  return s!"{binders} => ({ok}, {asInt cost ty}, ({ok} ∧ ({compare})))"

elab "readDecisionSpec " problem:str contract:str names:str : term => do
  let parsed := do
    direct (← Json.parse problem.getString) (← Json.parse contract.getString) (← Json.parse names.getString)
  let .ok source := parsed | throwError "invalid direct contract: {repr parsed}"
  let .ok stx := Parser.runParserCategory (← getEnv) `term source | throwError "invalid decision term"
  Elab.Term.elabTerm stx none

private def dataCells (model data : Json) : Read (List (List Int)) := do
  let ps ← readVars (← model.getObjVal? "params") false
  unless (← fields data).length == ps.length do throw "input field count"
  ps.mapM fun p => do
    let raw ← data.getObjVal? p.key
    let values ← match p.dim with
      | none => pure [← raw.getInt?]
      | some dim => do
        let n ← match dim with
          | .str k => do
            let axis ← findVar ps k
            unless axis.dim.isNone && axis.base == "Nat" do throw "invalid input axis"
            data.getObjValAs? Nat k
          | _ => dim.getNat?
        let xs ← (← items raw).mapM Json.getInt?
        unless xs.length == n do throw "wrong vector length"
        pure xs
    if p.base == "Nat" && values.any (· < 0) then throw "negative natural input"
    return values

elab "readDecisionData " problem:str instanceText:str : term => do
  let parsed := do dataCells (← Json.parse problem.getString) (← Json.parse instanceText.getString)
  let .ok data := parsed | throwError "invalid decision data: {repr parsed}"
  return toExpr data

end ORProof.FamilySource
