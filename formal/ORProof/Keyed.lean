import ORProof.Semantics

/- The source reads an association list by natural key. The lowered program
   reads a vector by position. Only integer arithmetic is shared. -/
namespace ORProof.Keyed
open Lean
open ORProof.Semantics (Point Variable box inside coverage)

abbrev Axes := List (String × List Nat)
abbrev Entries := List (Nat × Int)

inductive Value where
  | scalar (v : Int)
  | table (values : Entries)
  | vector (values : List Int)
  deriving ToExpr, DecidableEq

abbrev Context := List (String × Value)

structure Choice where
  name : String
  keys : Option (List Nat)
  lo : Int
  hi : Int
  deriving ToExpr, DecidableEq

def Choice.width (d : Choice) := (d.keys.map List.length).getD 1

inductive Expr where
  | lit (x : Int)
  | ref (name : String)
  | read (op name : String) (index : Expr)
  | binary (op : String) (a b : Expr)
  | fold (op name axis : String) (body : Expr)
  deriving ToExpr, Inhabited

structure Model where
  axes : Axes
  layout : List (String × String × List Nat)
  inputs : Context
  choices : List Choice
  assumptions : List Expr
  constraints : List Expr
  objective : Expr
  direction : String
  deriving ToExpr

def vars (s : Model) : List Variable :=
  s.choices.flatMap fun d => List.replicate d.width ⟨d.name,d.lo,d.hi⟩

def bindPoint (dense : Bool) : List Choice → Point → Option Context
  | [], [] => some []
  | [], _ => none
  | d :: ds, p => do
    let xs := p.take d.width
    guard (xs.length == d.width)
    let value ← match d.keys with
      | none => do
        let [x] := xs | none
        pure (Value.scalar x)
      | some ks => pure (if dense then Value.vector xs else Value.table (ks.zip xs))
    return (d.name, value) :: (← bindPoint dense ds (p.drop d.width))

private def bit (b : Bool) : Int := if b then 1 else 0

def applyOp (op : String) (left right : Option Int) : Option Int := do
  let a ← left
  if op == "and" && a == 0 then return 0
  if op == "or" && a == 1 then return 1
  let b ← right
  match op with
  | "and" | "or" => return b
  | "+" => return a + b
  | "-" => return a - b
  | "*" => return a * b
  | "max" => return max a b
  | "min" => return min a b
  | "==" => return bit (a == b)
  | "<" => return bit (a < b)
  | "<=" => return bit (a ≤ b)
  | "ceil_div" => if a ≥ 0 && b > 0 then return (a + b - 1) / b else none
  | _ => none

def access (op : String) (i : Nat) : Value → Option Int
  | .table xs => if op = "get" then xs.lookup i else
      if op = "has" then some (bit (xs.lookup i).isSome) else none
  | .vector xs => if op = "at" then xs[i]? else none
  | .scalar _ => none

def foldRule : String → Option (String × Int)
  | "forall" => some ("and", 1)
  | "exists" => some ("or", 0)
  | "sum_over" => some ("+", 0)
  | "product_over" => some ("*", 1)
  | _ => none

def eval (axes : Axes) (env : Context) (locals : List (String × Nat)) : Expr → Option Int
  | .lit x => some x
  | .ref name => do
    if let some k := locals.lookup name then return k
    let .scalar v ← env.lookup name | none
    return v
  | .read op name key => do
    let i ← eval axes env locals key
    guard (i ≥ 0)
    access op i.toNat (← env.lookup name)
  | .binary op a b => applyOp op (eval axes env locals a) (eval axes env locals b)
  | .fold op name axis body => do
    let keys ← axes.lookup axis
    let (bin, init) ← foldRule op
    keys.foldr (fun k rest => applyOp bin (eval axes env ((name,k)::locals) body) rest) (some init)

/-- An observation retains individual predicate values even if an earlier
    constraint or the aggregate feasibility test was false. -/
def observe (dense : Bool) (s : Model) (p : Point) : Option (List Int × Int) := do
  let tests ← s.assumptions.mapM (eval s.axes s.inputs [])
  guard (tests.all (· == 1))
  let env := (← bindPoint dense s.choices p) ++ s.inputs
  let flags ← s.constraints.mapM (eval s.axes env [])
  guard (flags.all (fun v => v == 0 || v == 1))
  return (flags, ← eval s.axes env [] s.objective)

private def equalAt (src ir : Model) (p : Point) : Bool :=
  match observe false src p, observe true ir p with
  | some a, some b => decide (a = b)
  | _, _ => false

def agrees (src ir : Model) : Bool :=
  decide (src.choices = ir.choices) && src.direction == ir.direction &&
    (box (vars src)).all (equalAt src ir)

theorem preserves {src ir : Model} (h : agrees src ir = true) (p : Point) (hp : inside (vars src) p) :
    inside (vars ir) p ∧ src.direction = ir.direction ∧
    ∃ flags cost, observe false src p = some (flags, cost) ∧ observe true ir p = some (flags, cost) := by
  simp only [agrees, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨dom, dir⟩, all⟩ := h
  refine ⟨by simpa [vars, dom] using hp, dir, ?_⟩
  have e := all p ((coverage _ _).mpr hp)
  unfold equalAt at e
  split at e
  · rename_i a b ha hb
    have eq : a = b := of_decide_eq_true e
    exact ⟨a.1,a.2,ha,eq ▸ hb⟩
  · contradiction

def packed (s : Model) : Option Context :=
  s.inputs.mapM fun (x,value) => do
    match value with
    | .scalar _ => return (x,value)
    | .table pairs =>
      let (_,keys) ← s.layout.lookup x
      return (x, .vector (← keys.mapM (fun k => pairs.lookup k)))
    | .vector _ => none

def aligned (src ir : Model) : Prop :=
  src.axes = ir.axes ∧ src.layout = ir.layout ∧ packed src = some ir.inputs

instance (src ir : Model) : Decidable (aligned src ir) := by unfold aligned; infer_instance

private def fields (obj : Json) : Except String (List (String × Json)) := do
  return ((← obj.getObj?).fold (fun rest k v => (k,v) :: rest) []).reverse

private def integer (j : Json) : Except String Int := do
  if let .bool b := j then return bit b
  fromJson? j

private def binary (op : String) (a b : Expr) : Except String Expr := do
  unless ["+","-","*","min","max","==","<","<=","and","or","ceil_div"].contains op do
    throw "unsupported operator"
  return .binary op a b

private partial def source (j : Json) : Except String Expr := do
  match j with
  | .str x => return .ref x
  | .arr #[.str op, .str x, .str axis, body] =>
    unless ["forall","exists","sum_over","product_over"].contains op do throw "invalid fold"
    return .fold op x axis (← source body)
  | .arr #[.str op, a, b] =>
    if op == "has" || op == "get" then return .read op (← a.getStr?) (← source b)
    binary op (← source a) (← source b)
  | _ => return .lit (← integer j)

private partial def target (j : Json) : Except String Expr := do
  match j with
  | .arr #[.str "literal", _, v, .arr #[]] => return .lit (← integer v)
  | .arr #[.str "global", _, .str x, .arr #[]] => return .ref x
  | .arr #[.str op, _, .null, .arr #[a,b]] =>
    let lhs ← target a
    if op == "at" then
      let .ref x := lhs | throw "expected a vector"
      return .read op x (← target b)
    binary op lhs (← target b)
  | _ => throw "invalid integer term key"

private def axisKeys (dense : Bool) (j : Json) : Except String (List Nat) := do
  if dense then return ← fromJson? j
  let keys ← j.getObjValAs? (List Nat) "keys"
  unless decide keys.Nodup do throw "duplicate key"
  match ← j.getObjValAs? String "order" with
  | "ascending" => return keys.mergeSort
  | "descending" => return keys.mergeSort (· ≥ ·)
  | _ => throw "unknown order"

private def num (kind : Json) : Bool := kind == .str "Int" || kind == .str "Nat"

private def shape (axes : Axes) (layout : Option Json) (x role : String) (kind : Json) :
    Except String (Option (String × List Nat)) := do
  if num kind then return none
  match layout, kind with
  | none, .arr #[.str "Map", .str axis, elem] =>
    let some keys := axes.lookup axis | throw "unknown axis"
    unless num elem do throw "integer map required"
    return some (axis, keys)
  | some ls, .arr #[.str "Vec", size, elem] =>
    let item ← ls.getObjVal? x
    let keys ← item.getObjValAs? (List Nat) "keys"
    unless num elem && (← fromJson? (α := Nat) size) == keys.length &&
        (← item.getObjValAs? String "role") == role do throw "layout mismatch"
    return some (← item.getObjValAs? String "axis", keys)
  | _, _ => throw "integer scalar or map required"

private def decode (raw data : Json) (dense : Bool) : Except String Model := do
  let tag ← raw.getObjValAs? String "schema"
  unless (if dense then tag == "orproof.keyed-ir.v1" else
      tag == "orproof.finite.v1" || tag == "orproof.finite.v2") do throw "schema"
  let axes ← (← fields (← raw.getObjVal? "sets")).mapM fun (x,j) => do
    return (x, ← axisKeys dense j)
  let layouts ← if dense then some <$> raw.getObjVal? "layouts" else pure none
  let mut index := #[]
  let mut inputs := #[]
  for (x,kind) in ← fields (← raw.getObjVal? "params") do
    let value ← match ← shape axes layouts x "parameter" kind with
      | none => pure (Value.scalar (← data.getObjValAs? Int x))
      | some (axis,keys) => do
        if dense then
          let vs ← data.getObjValAs? (List Int) x
          unless vs.length == keys.length do throw "vector length"
          index := index.push (x,axis,keys)
          pure (Value.vector vs)
        else
          let pairs ← data.getObjValAs? Entries x
          unless decide (pairs.map Prod.fst).Nodup && pairs.all (fun p => keys.contains p.1) do
            throw "partial map"
          let order := keys.filter (fun k => (pairs.lookup k).isSome)
          index := index.push (x,axis,order)
          pure (Value.table pairs)
    inputs := inputs.push (x,value)
  let mut choices := #[]
  for (x,d) in ← fields (← raw.getObjVal? "decisions") do
    let [lo,hi] ← d.getObjValAs? (List Int) "domain" | throw "domain"
    unless lo ≤ hi do throw "empty domain"
    let layout ← shape axes layouts x "decision" (← d.getObjVal? "type")
    if let some (axis, keys) := layout then index := index.push (x,axis,keys)
    choices := choices.push (Choice.mk x (layout.map Prod.snd) lo hi)
  if let some ls := layouts then
    unless (← fields ls).length == index.size do throw "extra layout"
  let parse := if dense then target else source
  return ⟨axes, index.toList, inputs.toList, choices.toList,
          ← (← raw.getObjValAs? (List Json) "assumptions").mapM parse,
          ← (← raw.getObjValAs? (List Json) "constraints").mapM parse,
          ← parse (← raw.getObjVal? "objective"), ← raw.getObjValAs? String "direction"⟩

elab "readKeyed " raw:str data:str : term => do
  match (do decode (← Json.parse raw.getString) (← Json.parse data.getString) false) with
  | .ok s => return toExpr s
  | .error e => throwError "source: {e}"

elab "readDense " raw:str data:str : term => do
  match (do decode (← Json.parse raw.getString) (← Json.parse data.getString) true) with
  | .ok s => return toExpr s
  | .error e => throwError "target: {e}"

end ORProof.Keyed
