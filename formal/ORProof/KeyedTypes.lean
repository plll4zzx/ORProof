import ORProof.Keyed

namespace ORProof.Keyed
open Lean

inductive Kind where
  | nat | int | rat | bool
  | vec (size : Nat) (element : Kind)
  deriving DecidableEq, ToExpr, Inhabited

def Kind.numeric : Kind → Bool
  | .nat | .int | .rat => true
  | _ => false

def inferBinary (op : String) (a b : Kind) : Option Kind := do
  match op with
  | "at" =>
    let .vec _ element := a | none
    guard (b = .nat ∨ b = .int)
    return element
  | "and" | "or" =>
    guard (a = .bool ∧ b = .bool)
    return .bool
  | "ceil_div" =>
    guard (a = .nat ∧ b = .nat)
    return .nat
  | "==" | "<" | "<=" =>
    guard (a.numeric && b.numeric)
    return .bool
  | "+" | "-" | "*" | "max" | "min" =>
    guard (a.numeric && b.numeric)
    if a = .rat ∨ b = .rat then return .rat
    if op = "-" ∨ a = .int ∨ b = .int then return .int
    return .nat
  | _ => none

/-- The literal's lexical class and the proposed result tag are distinct inputs. -/
inductive Tagged where
  | literal (tag lexical : Kind) (value : Expr)
  | global (tag : Kind) (name : String)
  | binary (tag : Kind) (op : String) (a b : Tagged)
  deriving ToExpr, Inhabited

abbrev Symbols := List (String × Kind)

def infer (symbols : Symbols) : Tagged → Option (Kind × Expr)
  | .literal tag actual value => do
    let .lit _ := value | none
    guard (tag = actual)
    return (tag, value)
  | .global tag x => do
    guard (symbols.lookup x = some tag)
    return (tag, .ref x)
  | .binary tag op a b => do
    let (left,x) ← infer symbols a
    let (right,y) ← infer symbols b
    guard (inferBinary op left right = some tag)
    if op = "at" then
      let .ref name := x | none
      return (tag, .read op name y)
    return (tag, .binary op x y)

structure TermKeys where
  parameters : Symbols
  decisions : Symbols
  assumptions : List Tagged
  constraints : List Tagged
  objective : Tagged
  deriving ToExpr

/-- Checks include unreachable operands. Assumptions cannot mention decisions. -/
def matchesTypes (keys : TermKeys) (ir : Model) : Bool :=
  let env := keys.parameters ++ keys.decisions
  let flags := fun (xs : List Expr) => xs.map fun e => (Kind.bool,e)
  decide ((env.map Prod.fst).Nodup) &&
  decide (keys.assumptions.mapM (infer keys.parameters) = some (flags ir.assumptions)) &&
  decide (keys.constraints.mapM (infer env) = some (flags ir.constraints)) &&
  match infer env keys.objective with
  | none => false
  | some (k,e) => k.numeric && decide (e = ir.objective)

private def scalarKind (j : Json) : Except String Kind := do
  match j with
  | .str "Nat" => return .nat
  | .str "Int" => return .int
  | .str "Rat" => return .rat
  | .str "Bool" => return .bool
  | _ => throw "unknown scalar type"

private def kind (j : Json) : Except String Kind := do
  match j with
  | .arr #[.str "Vec", n, elem] => return .vec (← fromJson? n) (← scalarKind elem)
  | _ => scalarKind j

private partial def tagged (j : Json) : Except String Tagged := do
  match j with
  | .arr #[.str "literal", t, v, .arr #[]] =>
    let n ← number v
    let actual : Kind := match v with
      | .bool _ => .bool
      | .obj _ => .rat
      | _ => if n.num < 0 then .int else .nat
    return .literal (← kind t) actual (.lit n)
  | .arr #[.str "global", t, .str name, .arr #[]] => return .global (← kind t) name
  | .arr #[.str op, t, .null, .arr #[a,b]] => return .binary (← kind t) op (← tagged a) (← tagged b)
  | _ => throw "invalid typed term"

private def keysFrom (raw : Json) : Except String TermKeys := do
  let params ← (← fields (← raw.getObjVal? "params")).mapM fun (x,t) => do
    return (x, ← kind t)
  let decisions ← (← fields (← raw.getObjVal? "decisions")).mapM fun (x,d) => do
    return (x, ← kind (← d.getObjVal? "type"))
  return ⟨params, decisions,
    ← (← raw.getObjValAs? (List Json) "assumptions").mapM tagged,
    ← (← raw.getObjValAs? (List Json) "constraints").mapM tagged,
    ← tagged (← raw.getObjVal? "objective")⟩

elab "readTermKeys " raw:str : term => do
  match Json.parse raw.getString >>= keysFrom with
  | .ok keys => return toExpr keys
  | .error e => throwError "typed terms: {e}"

end ORProof.Keyed
