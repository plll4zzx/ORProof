import ORProof.StackDecode

/- Decode the expanded v1 program independently of typed slots, blocks and
   successor addresses. Names and expressions come only from structured data. -/
namespace ORProof.ScalarSource
open Lean StackMachine StackDecode
abbrev Env := List (String × Nat)

def lookup (env : Env) (j : Json) : Decode Nat := do
  let some i := env.lookup (← j.getStr?) | throw "expected local"
  return i

def expr (params : List String) (env : Env) : Nat → Json → Decode StackMachine.Term
  | 0, _ => throw "expression depth"
  | n+1, j => do
    match j with
    | .bool b => return .num (bit b)
    | .num _ => return .num (← j.getInt?)
    | .str k =>
      if let some i := env.lookup k then return .load (.slot i)
      if k == "result" then return .result
      return .load (.input (← position params j))
    | _ =>
      let [op,a,b] ← items j | throw "binary expression"
      let sub := expr params env n
      return .bin (← operator (← op.getStr?)) (← sub a) (← sub b)

structure Region where
  stop : Nat
  slots : Nat
  link : Nat → List Block

def region (params names : List String) (answer : Option String) :
    Nat → Env → Nat → Nat → List Json → Decode Region
  | 0,_,_,_,_ => throw "body depth"
  | fuel+1,scope,start,width,rows => do
    let mut env := scope
    let mut r : Region := ⟨start,width,fun _ => []⟩
    for row in rows do
      let tag::args ← items row | throw "empty statement"
      let op ← tag.getStr?
      let pc := r.stop
      let k := r.slots
      let t := expr params env 128
      let child := region params names answer fuel env
      let prior := r.link pc
      let single := fun (instr : Instr) (slots : Nat) =>
        Region.mk (pc+1) slots (fun next => prior ++ [⟨instr,next,0⟩])
      match op,args with
      | "let",[dest,x] | "state",[dest,x] =>
        r := single (.init k false none (← t x)) (k+1)
        env := (← dest.getStr?,k)::env
      | "call",[dest,name,actual] =>
        let a ← (← items actual).mapM t
        r := single (.call k (← position names name) a false) (k+1)
        env := (← dest.getStr?,k)::env
      | "update",[pairs] =>
        let ws ← (← items pairs).mapM fun pair => do
          let [key,x] ← items pair | throw "write"
          return Update.mk (← lookup env key) none (← t x)
        r := single (.update ws) k
      | "phase",[phase] =>
        r := single (.phase (← position ["preprocess","train","query","compute","postprocess","verify"] phase)) k
      | "assert",[test] => r := single (.check (← t test)) k
      | "if",[test,yes,no] =>
        let g ← t test
        let a ← child (pc+1) k (← items yes)
        let b ← child a.stop a.slots (← items no)
        r := ⟨b.stop,b.slots,fun next =>
          let left := if pc+1 == a.stop then next else pc+1
          let right := if a.stop == b.stop then next else a.stop
          prior ++ [⟨.branch g,left,right⟩] ++ a.link next ++ b.link next⟩
      | "while",[test,inv,rank,body] =>
        let loop := Instr.loop (← t test) (← (← items inv).mapM t) (← t rank)
        let a ← child (pc+1) k (← items body)
        r := ⟨a.stop,a.slots,fun next =>
          prior ++ [⟨loop,if pc+1 == a.stop then pc else pc+1,next⟩] ++ a.link pc⟩
      | "choose",[dest,size,test,score,other] =>
        let fallback := other != .null
        let pick := Instr.choose (← lookup env dest) (← t size) (← t test) (← t score) fallback
        let a ← child (pc+1) k (← if fallback then items other else pure [])
        r := ⟨a.stop,a.slots,fun next =>
          let alt := if !fallback then 0 else if pc+1 == a.stop then next else pc+1
          prior ++ [⟨pick,next,alt⟩] ++ a.link next⟩
      | "return",[x] =>
        let exit ← match answer with
          | some key => do pure (Instr.finish [← t (← x.getObjVal? key)])
          | none => do pure (Instr.ret (← t x))
        r := ⟨pc+1,k,fun _ => prior ++ [⟨exit,0,0⟩]⟩
      | _,_ => throw "unsupported scalar statement"
    return r

def procedure (params names : List String) (answer : Option String) (src : Json) : Decode Proc := do
  let main := answer.isSome
  let args ← if main then pure [] else src.getObjValAs? (List Json) "params"
  let bindings ← args.zipIdx.mapM fun (a,i) => do
    let [key,ty] ← items a | throw "parameter"
    return ((← key.getStr?,i),(i,ty == .str "Nat"))
  let env := bindings.map Prod.fst
  let t := expr params env 128
  let pre ← if main then pure [] else (← src.getObjValAs? (List Json) "requires").mapM t
  let post ← if main then pure [] else (← src.getObjValAs? (List Json) "ensures").mapM t
  let ty ← if main then pure Json.null else src.getObjVal? "result"
  let rank ← if main then pure Json.null else src.getObjVal? "decreases"
  let bound ← if rank == .null then pure none else do pure (some (← t rank))
  let r ← region params names answer 128 env 0 args.length (← src.getObjValAs? (List Json) "body")
  return ⟨0,r.slots,bindings.map Prod.snd,pre,post,ty == .str "Nat",bound,0,r.link 0⟩

def reachable (ps : List Proc) (start : Nat) : List Nat :=
  (List.range ps.length).foldl (fun reached _ =>
    (reached ++ reached.flatMap fun i =>
      match ps[i]? with
      | none => []
      | some p => p.blocks.filterMap fun b =>
        match b.instr with
        | .call _ j _ _ => some j
        | _ => none).eraseDups) [start]

def program (src : Json) (params : List String) (answer : String) : Decode (List Proc) := do
  let helpers ← src.getObjValAs? (List Json) "procedures"
  let names ← (src::helpers).mapM (fun row => row.getObjValAs? String "name")
  let main ← procedure params names (some answer) src
  let ps := main :: (← helpers.mapM (procedure params names none))
  return ps.zipIdx.map fun (p,i) =>
    let blocks := p.blocks.map fun b =>
      match b.instr with
      | .call k j args _ => {b with instr := .call k j args ((reachable ps j).contains i)}
      | _ => b
    {p with level := (reachable ps i).length,blocks}

elab "readScalarSource " src:str params:str answer:str : term => do
  let parse : Decode (List Proc) := do
    program (← Json.parse src.getString) (← fromJson? (← Json.parse params.getString)) answer.getString
  match parse with
  | .ok ps => return toExpr ps
  | .error e => throwError e

end ORProof.ScalarSource
