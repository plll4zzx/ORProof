import ORProof.StackMachine

/- Independently read the typed procedure keys and raw data as data.
   No generated Lean expression, step or trace supplies control-flow edges. -/
namespace ORProof.StackDecode
open Lean ORProof.StackMachine

abbrev Decode := Except String

def items (x : Json) : Decode (List Json) := fromJson? x

def slot (x : Json) : Decode Nat := do
  let key ← x.getStr?
  unless key.startsWith "@" do throw "expected local slot"
  let some i := (key.drop 1).toNat? | throw "expected slot number"
  return i

def position (xs : List String) (x : Json) : Decode Nat := do
  let i := xs.idxOf (← x.getStr?)
  unless i < xs.length do throw "unbound symbol"
  return i

def reference (params : List String) (x : Json) : Decode Ref := do
  if (← x.getStr?).startsWith "@" then return .slot (← slot x)
  return .input (← position params x)

def operator : String → Decode Op
  | "+" => pure .add
  | "-" => pure .sub
  | "*" => pure .mul
  | "min" => pure .min
  | "max" => pure .max
  | "==" => pure .eq
  | "<" => pure .lt
  | "<=" => pure .le
  | "and" => pure .both
  | "or" => pure .either
  | _ => throw "unsupported operator"

def readTerm (params : List String) : Nat → Json → Decode ORProof.StackMachine.Term
  | 0, _ => throw "term depth exceeded"
  | n+1, j => do
    let [tag,_,v,args] ← items j | throw "typed expression"
    let sub := readTerm params n
    match ← tag.getStr?, ← items args with
    | "global", [] =>
      if v == Json.str "result" then return .result
      return .load (← reference params v)
    | "literal", [] =>
      if let .bool b := v then return .num (bit b)
      return .num (← v.getInt?)
    | "local", [] => return .localVar (← v.getNat?)
    | "at", [a,b] =>
      let .load r ← sub a | throw "expected vector reference"
      return .index r (← sub b)
    | "sum", [a,b] => return .sum (← sub a) (← sub b)
    | "maximum", [a,b,c] => return .maximum (← sub a) (← sub b) (← sub c)
    | "ceil_div", [a,b] => return .ceilDiv (← sub a) (← sub b)
    | op, [a,b] => return .bin (← operator op) (← sub a) (← sub b)
    | _,_ => throw "unsupported expression"

def maybe (params : List String) (x : Json) : Decode (Option ORProof.StackMachine.Term) := do
  if x == .null then return none
  return some (← readTerm params 256 x)

def readBlock (params names : List String) (main : Bool) (row : Json) : Decode Block := do
  let [tag,raw,target,alt] ← items row | throw "typed block"
  let t := readTerm params 256
  let args ← items raw
  let op ← tag.getStr?
  let instr : Instr ← match op,args with
    | "choose", [i,n,test,score,fallback] => do
      pure (.choose (← slot i) (← t n) (← t test) (← t score) (← fallback.getBool?))
    | "phase", [a] => do
      let phases := ["preprocess","train","query","compute","postprocess","verify"]
      pure (.phase (← position phases a))
    | "state", [i,v,n] | "let", [i,v,n] => do
      let [_,ty,_,_] ← items v | throw "initializer"
      let vector := n != .null || (ty.getArr?).isOk
      pure (.init (← slot i) vector (← maybe params n) (← t v))
    | "update", ws => do
      let changes ← ws.mapM fun w => do
        let [i,a,b] ← items w | throw "write"
        pure (Update.mk (← slot i) (← maybe params a) (← t b))
      pure (.update changes)
    | "if", [a] => do pure (.branch (← t a))
    | "assert", [a] => do pure (.check (← t a))
    | "while", [a,inv,r] => do pure (.loop (← t a) (← (← items inv).mapM t) (← t r))
    | "call", [i,name,actual,recur] => do
      pure (.call (← slot i) (← position names name) (← (← items actual).mapM t) (← recur.getBool?))
    | "return", vs => do
      if main then
        let outputs ← vs.mapM fun v => do
          let [_,x] ← items v | throw "decision binding"
          t x
        pure (.finish outputs)
      else
        let [x] := vs | throw "helper result"
        pure (.ret (← t x))
    | _,_ => throw "unsupported instruction"
  return ⟨instr,(← target.getInt?).toNat,(← alt.getInt?).toNat⟩

def readProc (params names : List String) (j : Json) : Decode Proc := do
  let [_,args,ty,pre,post,rank,layout,code,entry] ← items j | throw "typed procedure"
  let t := readTerm params 256
  let inputs ← (← items args).mapM fun a => do
    let [k,kind] ← items a | throw "scalar parameter"
    pure (← slot k,kind == .str "Nat")
  let blocks ← (← items code).mapM (readBlock params names (ty == .null))
  return ⟨0, (← items layout).length, inputs, (← (← items pre).mapM t),
    (← (← items post).mapM t), ty == .str "Nat", (← maybe params rank), (← entry.getNat?), blocks⟩

def level (procs : List Proc) (i : Nat) : Nat :=
  let extend := fun (reached : List Nat) (_ : Nat) =>
    (reached ++ reached.flatMap fun j =>
      match procs[j]? with
      | none => []
      | some p => p.blocks.filterMap fun b =>
        match b.instr with
        | .call _ target _ _ => some target
        | _ => none).eraseDups
  ((List.range procs.length).foldl extend [i]).length

def decode (ir data : Json) : Decode Program := do
  let params ← ir.getObjValAs? (List String) "parameters"
  let xs ← params.mapM fun key => do
    let v ← data.getObjVal? key
    match v with
    | .arr _ => fromJson? (α := List Int) v
    | _ => pure [← v.getInt?]
  let rows ← ir.getObjValAs? (List Json) "procedures"
  let names ← rows.mapM fun j => do
    let name::_ ← items j | throw "procedure name"
    name.getStr?
  let procs ← rows.mapM (readProc params names)
  return ⟨xs,procs.zipIdx.map fun (p,i) => {p with level := level procs i}⟩

elab "readStackMachine " ir:str raw:str : term => do
  let parse : Decode Program := do decode (← Json.parse ir.getString) (← Json.parse raw.getString)
  match parse with
  | .ok p => return toExpr p
  | .error e => throwError e

end ORProof.StackDecode
