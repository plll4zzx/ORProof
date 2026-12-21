import ORProof.Semantics
import ORProof.Expected

/- A finite integer vector profile. The two decoders have distinct inputs:
   original JSON declarations and reified Term.key trees from the typed IR.
   Elaboration resolves binders. Evaluation and the final claim live in the kernel. -/
namespace ORProof.VectorTask
open Lean ORProof.Semantics

inductive Tree where
  | lit (x : Int)
  | global (name : String)
  | localIdx (i : Nat)
  | binary (op : String) (a b : Tree)
  | fold (op : String) (count body fallback : Tree)
  deriving ToExpr, Inhabited

structure Model where
  signature : String
  params : List (String × List Int)
  decision : String
  extents : List String
  size : Nat
  assumptions : List Tree
  constraints : List Tree
  objective : Tree
  minimize : Bool
  ratio : Bool
  num : Int
  den : Int
  bound : Option Tree
  deriving ToExpr

private structure Node where
  tree : Tree
  kind : Json
  key : Json
  deriving Inhabited

private def str := Json.str
private def arr (xs : List Json) := Json.arr xs.toArray

private def node (t : Tree) (op : String) (kind : Json) (value := Json.null)
    (args : List Json := []) : Node :=
  ⟨t,kind,arr [str op,kind,value,arr args]⟩

private def numeric (a : Json) : Bool := a == str "Nat" || a == str "Int"

private def wider (a b : Json) : Json :=
  if a == str "Int" || b == str "Int" then str "Int" else str "Nat"

private partial def parseTree (decls raw : Json) (scope : List String := []) : Except String Node := do
  match raw with
  | .str name =>
    if name ∈ scope then
      let i := scope.idxOf name
      return node (.localIdx i) "local" (str "Nat") (toJson i)
    return node (.global name) "global" (← decls.getObjVal? name) raw
  | .num _ =>
    let x ← fromJson? (α := Int) raw
    return node (.lit x) "literal" (str (if x < 0 then "Int" else "Nat")) raw
  | .bool b =>
    return node (.lit (if b then 1 else 0)) "literal" (str "Bool") raw
  | .arr args =>
    match args.toList with
    | .str op :: .str name :: n :: body :: rest =>
      unless (op == "sum" && rest.isEmpty) || (op == "maximum" && rest.length == 1) do
        throw "unsupported binder"
      let size ← parseTree decls n scope
      let expr ← parseTree decls body (name :: scope)
      unless size.kind == str "Nat" && numeric expr.kind do throw "invalid fold"
      if let [fallback] := rest then
        let init ← parseTree decls fallback scope
        unless numeric init.kind do throw "invalid maximum default"
        return node (.fold op size.tree expr.tree init.tree) op (wider expr.kind init.kind)
          .null [size.key,expr.key,init.key]
      return node (.fold op size.tree expr.tree (.lit 0)) op expr.kind .null [size.key,expr.key]
    | [.str op,x,y] =>
      let a ← parseTree decls x scope
      let b ← parseTree decls y scope
      let kind ← match op with
        | "at" => do
          let #[.str "Vec", _, k] ← a.kind.getArr? | throw "vector expected"
          unless numeric b.kind do throw "integer index expected"
          pure k
        | "and" | "or" => do
          unless a.kind == str "Bool" && b.kind == str "Bool" do throw "boolean arguments"
          pure (str "Bool")
        | "ceil_div" => do
          unless a.kind == str "Nat" && b.kind == str "Nat" do throw "natural arguments"
          pure (str "Nat")
        | _ => do
          unless numeric a.kind && numeric b.kind do throw "arithmetic arguments"
          match op with
          | "<" | "<=" | "==" => pure (str "Bool")
          | "-" => pure (str "Int")
          | "+" | "*" | "min" | "max" => pure (wider a.kind b.kind)
          | _ => throw "unknown operator"
      return node (.binary op a.tree b.tree) op kind .null [a.key,b.key]
    | _ => throw "invalid operation"
  | _ => throw "unsupported literal"

private def extent (data size : Json) : Except String Nat := do
  match size with
  | .str key => data.getObjValAs? Nat key
  | _ => fromJson? size

private def entries (obj : Json) : Except String (List (String × Json)) := do
  return (← obj.getObj?).fold (fun rest k v => (k,v) :: rest) []

private def decode (problem data contract : Json) : Except String Model := do
  unless (← problem.getObjValAs? String "schema") == "orproof.problem.v1" &&
      (← contract.getObjValAs? String "schema") == "orproof.contract.v1" do throw "wrong schema"
  let params ← problem.getObjVal? "params"
  let mut inputs := #[]
  let mut extents := []
  for (k,t) in (← entries params) do
    let (elem,values) ← match t with
      | .str _ => pure (t, [← data.getObjValAs? Int k])
      | .arr #[.str "Vec", n, ty] => do
        if let .str axis := n then extents := axis :: extents
        let xs ← data.getObjValAs? (List Int) k
        unless xs.length == (← extent data n) do throw "vector length"
        pure (ty,xs)
      | _ => throw "unsupported parameter"
    unless numeric elem && (elem != str "Nat" || values.all (· ≥ 0)) do throw "integer parameter"
    inputs := inputs.push (k,values)
  let decisions ← problem.getObjVal? "decisions"
  let [(name,decl)] := (← entries decisions) | throw "one vector required"
  let t ← decl.getObjVal? "type"
  let .arr #[.str "Vec", dim, elem] := t | throw "vector decision required"
  if let .str axis := dim then extents := axis :: extents
  let n ← extent data dim
  unless numeric elem && n ≤ 8 && (← decl.getObjValAs? (List Int) "domain") == [0,1] do
    throw "binary integer vector of size at most eight"
  let env := params.setObjVal! name t
  let assumptions ← (← problem.getObjValAs? (List Json) "assumptions").mapM (parseTree params · [])
  let constraints ← (← problem.getObjValAs? (List Json) "constraints").mapM (parseTree env · [])
  let obj ← parseTree env (← problem.getObjVal? "objective")
  unless numeric obj.kind && (assumptions ++ constraints).all (·.kind == str "Bool") do
    throw "non-Boolean condition or non-integer cost"
  let direction ← problem.getObjValAs? String "direction"
  unless direction == "minimize" || direction == "maximize" do throw "wrong direction"
  let [goal] ← contract.getObjValAs? (List Json) "guarantees" | throw "single goal required"
  let kind ← goal.getObjValAs? String "kind"
  let mut bound : Option Node := none
  let mut num := (1 : Nat)
  let mut den := (1 : Nat)
  let mut reference := Json.null
  if kind == "ratio" then
    reference ← goal.getObjVal? "reference"
    let amount ← goal.getObjVal? "amount"
    let [x,y] ← (match amount with
      | .num _ => do pure [← fromJson? (α := Int) amount, 1]
      | _ => amount.getObjValAs? (List Int) "rat") | throw "invalid factor"
    unless (x ≥ y && y > 0) || (x ≤ y && y < 0) do throw "invalid factor"
    let a := x.natAbs
    let b := y.natAbs
    num := a / Nat.gcd a b
    den := b / Nat.gcd a b
    if reference != str "optimum" then
      unless reference == str (if direction == "minimize" then "lower" else "upper") do
        throw "wrong bound direction"
      let expr ← parseTree params (← goal.getObjVal? "bound")
      unless numeric expr.kind do throw "non-integer bound"
      bound := some expr
  else if kind != "optimal" then throw "unsupported goal"
  let stamp := arr [params,data,decisions,arr (assumptions.map Node.key),arr (constraints.map Node.key),
    obj.key,str direction,← contract.getObjVal? "scope",← contract.getObjVal? "actions",
    ← contract.getObjVal? "stop",← contract.getObjVal? "steps",str kind,reference,
    toJson num,toJson den,(bound.map Node.key).getD .null]
  return ⟨stamp.compress,inputs.toList,name,extents,n,assumptions.map Node.tree,constraints.map Node.tree,
          obj.tree,direction == "minimize",kind == "ratio",num,den,bound.map Node.tree⟩

elab "readVectorModel " problem:str data:str contract:str : term => do
  let result := do
    decode (← Json.parse problem.getString) (← Json.parse data.getString) (← Json.parse contract.getString)
  match result with
  | .ok s => return toExpr s
  | .error msg => throwError "invalid vector task: {msg}"

elab "readVectorIR " data:str : term => do
  match Json.parse data.getString with
  | .ok obj => return toExpr obj.compress
  | .error msg => throwError "invalid IR: {msg}"

/- The host supplies the original unit declaration separately from the
   elaborated terms. The kernel checks operations on the decoded source tree.
   Repeated atoms are intentional: multiply adds exponents, divide negates. -/
abbrev Powers := List (String × Int)

structure UnitSource where
  signature : String
  params : List (String × Powers)
  decision : String × Powers
  objective : Powers
  deriving ToExpr

private def parsePowers (s : String) : Except String Powers := do
  unless 0 < s.length && s.length ≤ 128 do throw "invalid unit length"
  let mut out := []
  let mut first := true
  for group in s.splitOn "/" do
    let mut sign : Int := if first then 1 else -1
    for atom in group.splitOn "*" do
      if atom.isEmpty then throw "missing unit atom"
      unless (["1","count","binary","index","dimensionless"].contains atom ||
              atom.endsWith "_index") do
        out := (atom,sign) :: out
      sign := 1
    first := false
  return out

private def decodeUnits (raw : Json) : Except String UnitSource := do
  unless (← entries raw).length == 3 do throw "unexpected unit role"
  let params ← (← entries (← raw.getObjVal? "parameters")).mapM fun (name,value) => do
    return (name, ← parsePowers (← value.getStr?))
  let [(name,label)] := (← entries (← raw.getObjVal? "decisions")) | throw "one decision unit"
  return ⟨raw.compress,params,(name, ← parsePowers (← label.getStr?)),
          ← parsePowers (← raw.getObjValAs? String "objective")⟩

elab "readVectorUnits " raw:str : term => do
  match Json.parse raw.getString >>= decodeUnits with
  | .ok u => return toExpr u
  | .error msg => throwError "invalid vector units: {msg}"

private def exponent (d : Powers) (name : String) : Int :=
  d.foldl (fun n p => if p.1 == name then n + p.2 else n) 0

private def equivalent (a b : Powers) : Bool :=
  (a ++ b).all fun p => exponent a p.1 == exponent b p.1

private inductive Dimension where
  | literal
  | known (d : Powers)

private def Dimension.powers : Dimension → Powers
  | .literal => []
  | .known d => d

private def compatible : Dimension → Dimension → Option Dimension
  | .literal, x | x, .literal => some x
  | .known a, .known b => if equivalent a b then some (.known a) else none

private def inferUnit (env : List (String × Powers)) : Tree → Option Dimension
  | .lit _ => some .literal
  | .localIdx _ => some (.known [])
  | .global name => Dimension.known <$> env.lookup name
  | .fold op size body fallback => do
      let n ← inferUnit env size
      guard (equivalent n.powers [])
      let a ← inferUnit env body
      if op == "sum" then return a
      guard (op == "maximum")
      compatible a (← inferUnit env fallback)
  | .binary op lhs rhs => do
      let a ← inferUnit env lhs
      let b ← inferUnit env rhs
      match op with
      | "at" => do
          guard (equivalent b.powers [])
          return a
      | "*" | "ceil_div" => do
          if let (.literal,.literal) := (a,b) then return .literal
          let right := if op == "*" then b.powers else b.powers.map fun p => (p.1,-p.2)
          return .known (a.powers ++ right)
      | "+" | "-" | "max" | "min" => compatible a b
      | "==" | "<" | "<=" => do
          let _ ← compatible a b
          return .known []
      | "and" | "or" => do
          guard (equivalent a.powers [] && equivalent b.powers [])
          return .known []
      | _ => none

def unitsConsistent (s : Model) (u : UnitSource) : Bool :=
  let env := u.decision :: u.params
  let matchesUnit (d : Powers) (t : Tree) :=
    ((inferUnit env t).bind fun x => compatible (.known d) x).isSome
  s.decision == u.decision.1 && s.params.map Prod.fst == u.params.map Prod.fst &&
  s.extents.all (fun k => ((u.params.lookup k).map (equivalent [])).getD false) &&
  (s.assumptions ++ s.constraints).all (matchesUnit []) &&
  matchesUnit u.objective s.objective &&
  (s.bound.map (matchesUnit u.objective)).getD true

private def evalOp (op : String) (a b : Int) : Option Int :=
  match op with
  | "+" => some (a + b)
  | "-" => some (a - b)
  | "*" => some (a * b)
  | "min" => some (min a b)
  | "max" => some (max a b)
  | "ceil_div" => if b > 0 then some ((a + b - 1) / b) else none
  | "<=" => some (if a ≤ b then 1 else 0)
  | "<" => some (if a < b then 1 else 0)
  | "==" => some (if a = b then 1 else 0)
  | "and" => some (if a = 1 ∧ b = 1 then 1 else 0)
  | "or" => some (if a = 1 ∨ b = 1 then 1 else 0)
  | _ => none

def lookup (s : Model) (p : Point) (name : String) : Option Point :=
  if name == s.decision then some p else s.params.lookup name

def eval (s : Model) (p : Point) (bound : List Int) : Tree → Option Int
  | .lit i => some i
  | .global name => do
    let [x] ← lookup s p name | none
    return x
  | .localIdx i => bound[i]?
  | .binary op a b => do
    if op == "at" then
      let .global name := a | none
      let i ← eval s p bound b
      if i < 0 then none else (← lookup s p name)[i.toNat]?
    else
      let x ← eval s p bound a
      if op == "and" && x == 0 then return 0
      if op == "or" && x == 1 then return 1
      evalOp op x (← eval s p bound b)
  | .fold op n body fallback => do
    let count ← eval s p bound n
    guard (count ≥ 0)
    let values ← (List.range count.toNat).mapM fun i => eval s p (Int.ofNat i :: bound) body
    if op == "sum" then return values.sum
    match values with
    | [] => eval s p bound fallback
    | h :: rest => some (rest.foldl max h)

def evaluate (s : Model) (p : Point) : Option (Bool × Int) := do
  let guards ← s.assumptions.mapM (eval s p [])
  guard (guards.all (· == 1))
  let flags ← s.constraints.mapM (eval s p [])
  return (flags.all (· == 1), ← eval s p [] s.objective)

def variables (s : Model) : List Variable := List.replicate s.size ⟨s.decision,0,1⟩

def betterValue (s : Model) (a b : Int) : Bool :=
  if s.minimize then decide (a ≤ b) else decide (b ≤ a)

def lowerOrUpper (s : Model) (opt : Int) : Option Int :=
  match s.bound with
  | none => some opt
  | some t => eval s [] [] t

/-- Only a decision on this instance. Failure against a loose reference does
    not imply failure against the optimum or against the input family. -/
def meets (s : Model) (cost ref : Int) : Bool :=
  if !s.ratio then cost == ref else
  if s.minimize then decide (s.den * cost ≤ s.num * ref)
  else decide (s.den * ref ≤ s.num * cost)

def dominates (s : Model) (opt : Int) : Bool :=
  (box (variables s)).all fun p =>
    match evaluate s p with
    | none => false
    | some (ok,value) => !ok || (betterValue s opt value && (!s.ratio || decide (0 ≤ value)))

def Optimum (s : Model) (w : Point) (opt : Int) : Prop :=
  inside (variables s) w ∧ evaluate s w = some (true,opt) ∧
  ∀ p v, inside (variables s) p → evaluate s p = some (true,v) →
    betterValue s opt v = true ∧ (s.ratio = true → 0 ≤ v)

theorem certifyValue (s : Model) (w : Point) (opt : Int)
    (mem : w ∈ box (variables s)) (found : evaluate s w = some (true,opt))
    (all : dominates s opt = true) : Optimum s w opt := by
  refine ⟨(coverage _ _).mp mem, found, ?_⟩
  intro p v insideBox ev
  have h := List.all_eq_true.mp all p ((coverage _ _).mpr insideBox)
  cases hr : s.ratio <;> simpa [ev,hr] using h

def Exit (s : Model) (p : Point) (value opt ref : Int) (verdict : Bool) : Prop :=
  (∃ w, Optimum s w opt) ∧ inside (variables s) p ∧ evaluate s p = some (true,value) ∧
  lowerOrUpper s opt = some ref ∧ betterValue s ref opt = true ∧
  (!s.ratio || decide (0 ≤ ref)) = true ∧ meets s value ref = verdict

theorem certifyExit (s : Model) (p w : Point) (value opt ref : Int) (verdict : Bool)
    (known : Optimum s w opt) (mem : p ∈ box (variables s))
    (ev : evaluate s p = some (true,value)) (base : lowerOrUpper s opt = some ref)
    (direction : betterValue s ref opt = true) (sign : (!s.ratio || decide (0 ≤ ref)) = true)
    (result : meets s value ref = verdict) : Exit s p value opt ref verdict :=
  ⟨⟨w,known⟩,(coverage _ _).mp mem,ev,base,direction,sign,result⟩

/-- Safety of every reached partial operation on an integer expression.
    A guard is always checked, the second operand only when it is demanded. -/
def Domain (s : Model) (p : Point) (b : List Int) : Tree → Prop
  | .lit _ => True
  | .global name => ∃ v, lookup s p name = some [v]
  | .localIdx i => i < b.length
  | .binary op a c =>
    if op = "at" then
      Domain s p b c ∧ ∃ name xs i, a = .global name ∧ lookup s p name = some xs ∧
        eval s p b c = some i ∧ 0 ≤ i ∧ i.toNat < xs.length
    else
      Domain s p b a ∧ ∃ x, eval s p b a = some x ∧
        ((op = "and" ∧ x = 0) ∨ (op = "or" ∧ x = 1) ∨
         (Domain s p b c ∧ ∃ y, eval s p b c = some y ∧ (op = "ceil_div" → 0 < y)))
  | .fold op n body fallback =>
    Domain s p b n ∧ ∃ k, eval s p b n = some k ∧ 0 ≤ k ∧
      (∀ i : Nat, i < k.toNat → Domain s p (Int.ofNat i :: b) body) ∧
      (op ≠ "sum" → k = 0 → Domain s p b fallback)

private theorem reached {α β : Type} {xs : List α} {ys : List β} {f : α → Option β}
    (h : xs.mapM f = some ys) : ∀ x ∈ xs, ∃ y, f x = some y := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : f x <;> simp [hx] at h
    cases ht : xs.mapM f <;> simp [ht] at h
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨_, hx⟩
    · exact ih ht z hz

theorem evalDomain {s : Model} {p : Point} {b : List Int} {t : Tree} {v : Int}
    (h : eval s p b t = some v) : Domain s p b t := by
  induction t generalizing b v with
  | lit => trivial
  | global name =>
    rw [eval] at h
    cases hx : lookup s p name with
    | none => simp [hx] at h
    | some xs =>
      cases xs with
      | nil => simp [hx] at h
      | cons x xs =>
        cases xs with
        | nil => exact ⟨x, hx⟩
        | cons => simp [hx] at h
  | localIdx i =>
    rw [eval] at h
    exact (List.getElem?_eq_some_iff.mp h).choose
  | binary op a c ha hc =>
    rw [Domain]
    split
    · subst op
      cases a <;> simp [eval] at h
      rename_i name
      cases hi : eval s p b c <;> simp [hi] at h
      rename_i i
      obtain ⟨nonneg, hv⟩ := h
      cases hx : lookup s p name <;> simp [hx] at hv
      exact ⟨hc hi, name, _, i, rfl, hx, rfl, nonneg, (List.getElem?_eq_some_iff.mp hv).choose⟩
    next hnot =>
      simp [eval, hnot] at h
      cases hx : eval s p b a <;> simp [hx] at h
      rename_i x
      refine ⟨ha hx, x, rfl, ?_⟩
      by_cases hand : op = "and" ∧ x = 0
      · exact .inl hand
      by_cases hor : op = "or" ∧ x = 1
      · exact .inr (.inl hor)
      simp [hand, hor] at h
      cases hy : eval s p b c <;> simp [hy] at h
      rename_i y
      refine .inr (.inr ⟨hc hy, y, rfl, ?_⟩)
      rintro rfl
      by_cases pos : 0 < y
      · exact pos
      change (if 0 < y then some ((x + y - 1) / y) else none) = some v at h
      simp [pos] at h
  | fold op n body fallback hn hb hf =>
    rw [eval] at h
    cases hk : eval s p b n <;> simp [hk] at h
    rename_i k
    by_cases nonneg : 0 ≤ k
    · simp [guard, nonneg, failure] at h
      cases hm : (List.range k.toNat).mapM (fun (i : Nat) => eval s p ((i : Int) :: b) body) <;>
        simp [hm] at h
      refine ⟨hn hk, k, hk, nonneg, ?_, ?_⟩
      · intro i hi
        obtain ⟨_, hv⟩ := reached hm i (List.mem_range.mpr hi)
        exact hb hv
      · intro notSum zero
        subst k
        simp at hm
        subst_vars
        simp [notSum] at h
        exact hf h
    · simp [guard, nonneg, failure] at h

/-- Feasibility is deliberately unrestricted. Even a rejected assignment
    must have defined constraints and an objective. -/
def ModelDomain (s : Model) (p : Point) : Prop :=
  (∀ t ∈ s.assumptions, Domain s p [] t) ∧
  (∀ t ∈ s.constraints, Domain s p [] t) ∧ Domain s p [] s.objective

theorem evaluateDomain {s : Model} {p : Point} {result : Bool × Int}
    (h : evaluate s p = some result) : ModelDomain s p := by
  unfold evaluate at h
  cases ha : s.assumptions.mapM (eval s p []) <;> simp [ha] at h
  rename_i guards
  simp [guard, failure] at h
  split at h
  case isFalse => contradiction
  simp at h
  cases hc : s.constraints.mapM (eval s p []) <;> simp [hc] at h
  cases ho : eval s p [] s.objective <;> simp [ho] at h
  refine ⟨?_, ?_, evalDomain ho⟩
  · intro t ht
    obtain ⟨_, ht'⟩ := reached ha t ht
    exact evalDomain ht'
  · intro t ht
    obtain ⟨_, ht'⟩ := reached hc t ht
    exact evalDomain ht'

theorem referenceDomain {s : Model} {opt ref : Int}
    (h : lowerOrUpper s opt = some ref) :
    ∀ t, s.bound = some t → Domain s [] [] t := by
  intro t ht
  simp [lowerOrUpper, ht] at h
  exact evalDomain h

end ORProof.VectorTask
