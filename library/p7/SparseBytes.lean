/- The original columns are traversed once to build row supports.
   Column zero denotes the constant 1. Equality rows give two residuals.
   No constraint is dropped when its multiplier is zero. -/
namespace ORProof.SparseBytes
open ORProof.SparseDual

structure Model where
  names : List String
  rows : List Row
  objective : Row
  deriving Lean.ToExpr, DecidableEq

def negate (r : Row) : Row := r.map fun (i,a) => (i,-a)

structure Coefficients where
  byName : RawMps.Index Row
  bounds : List Row
  index : Nat
  deriving Lean.ToExpr, DecidableEq

def insertColumn (st : Coefficients)
    (entry : (String × List (String × Int)) × ORProof.Semantics.Variable) : Coefficients := Id.run do
    let (col,v) := entry
    let ⟨start,bounds,index⟩ := st
    let mut byName := start
    for (r,a) in col.2 do
      byName := byName.add r ((index,a) :: (byName.get? r).getD [])
    let lo : Row := [(0,v.lo),(index,-1)]
    let hi : Row := [(0,-v.hi),(index,1)]
    return ⟨byName,hi :: lo :: bounds,index+1⟩

def entries (m : RawMps.Layout) := m.columns.zip m.variables
def coefficients (m : RawMps.Layout) : Coefficients :=
  (entries m).foldl insertColumn ⟨.empty,[],1⟩

def makeModel (m : RawMps.Layout) (st : Coefficients) : Model := Id.run do
  let ⟨byName,bounds,_⟩ := st
  let mut rhs : RawMps.Index Int := .empty
  for (r,v) in m.values do rhs := rhs.add r v
  let row := fun n => (0,-((rhs.get? n).getD 0)) :: (byName.get? n).getD []
  let rows := m.rules.flatMap fun (n,k) =>
    let r := row n
    if k == "E" then [r,negate r] else if k == "G" then [negate r] else [r]
  return ⟨m.variables.map (·.name), rows ++ bounds.reverse, row m.objective⟩

def compile (m : RawMps.Layout) : Except String Model := do
  if m.direction != "minimize" then throw "expected minimization"
  return makeModel m (coefficients m)

def lex (bytes : List Nat) : Except String (List (List String)) := do
  unless bytes.all (fun n => n == 10 || n == 13 || (32 ≤ n && n ≤ 126)) do
    throw "expected ASCII MPS"
  return RawMps.tokenize (String.mk (bytes.map Char.ofNat))

def decode (bytes : List Nat) : Except String Model := do
  compile (← RawMps.assemble (← lex bytes))

open Lean in
elab "readTokens " raw:str : term => do
  return toExpr (RawMps.tokenize raw.getString)

open Lean in
elab "readLayout " raw:str : term => do
  match RawMps.layout raw.getString with
  | .ok t => return toExpr t
  | .error msg => throwError "unsupported sparse input: {msg}"

open Lean in
elab "readSparse " raw:str : term => do
  match decode (raw.getString.toList.map Char.toNat) with
  | .ok m => return toExpr m
  | .error msg => throwError "unsupported sparse input: {msg}"

def checked {α : Type} [DecidableEq α] (result : Except String α) (expected : α) : Bool :=
  match result with
  | .error _ => false
  | .ok actual => decide (actual = expected)

theorem checkedEq {α : Type} [DecidableEq α] (r : Except String α) (expected : α)
    (h : checked r expected = true) : r = .ok expected := by
  cases r with
  | error e => contradiction
  | ok a => exact congrArg Except.ok (of_decide_eq_true h)

theorem compose (bs : List Nat) (ts : List (List String)) (layout : RawMps.Layout) (m : Model)
    (a : lex bs = .ok ts) (b : RawMps.assemble ts = .ok layout)
    (c : compile layout = .ok m) : decode bs = .ok m := by
  unfold decode
  rw [a]
  change (RawMps.assemble ts >>= compile) = _
  rw [b]
  exact c

def Feasible (m : Model) (x : Point) : Prop :=
  x 0 = 1 ∧ ∀ r ∈ m.rows, dot x r ≤ 0

theorem semantic (m : Model) (rs : Rows) (eq : rs.map Prod.snd = m.rows)
    (x : Point) : valid true rs x ↔ Feasible m x := by
  unfold valid Feasible holds
  rw [← eq]
  simp only [List.all_eq_true, decide_eq_true_eq, List.mem_map]
  constructor
  · intro h
    refine ⟨h.2.1 trivial, ?_⟩
    rintro r ⟨a,ha,rfl⟩
    exact h.2.2 _ ha
  · intro h
    exact ⟨by have := h.1; omega, fun _ => h.1, fun a ha => h.2 _ ⟨a,ha,rfl⟩⟩

-- A proposed integer cut must be derived from original inequalities.
-- Only source indices and multipliers are supplied, never replacement rows.
def pick (m : Model) (ids : List (Nat × Nat)) : Rows :=
  ids.map fun (i,w) => (w,m.rows[i]?.getD [])

theorem picked (m : Model) (ids : List (Nat × Nat)) (x : Point) (h : Feasible m x) :
    valid true (pick m ids) x := by
  refine ⟨by have := h.1; omega, fun _ => h.1, ?_⟩
  simp only [holds,pick,List.all_map,List.all_eq_true,Function.comp_apply,decide_eq_true_eq]
  rintro ⟨i,w⟩ _
  cases hi : m.rows[i]? with
  | none => exact Int.le_refl 0
  | some r => exact h.2 r (List.mem_of_getElem? hi)

theorem derive (m : Model) (ids : List (Nat × Nat)) (c : Row) (k b z : Int)
    (ok : cert (pick m ids) c k b = true) (pos : 0 < k) (cut : k*(z-1) < b) :
    ∀ x, Feasible m x → dot x ((0,z)::scale (-1) c) ≤ 0 := by
  intro x h
  have below := rounded ok pos cut x (picked m ids x h)
  rw [dot, scaled, h.1, Int.mul_one]
  omega

theorem result (bs : List Nat) (m : Model) (rs : Rows) (x : Point) (k b z u : Int)
    (src : decode bs = .ok m) (eq : rs.map Prod.snd = m.rows)
    (point : valid true rs x) (price : dot x m.objective = u)
    (extra : Rows) (justified : ∀ y, Feasible m y → holds y extra = true)
    (ok : cert (rs ++ extra) m.objective k b = true) (pos : 0 < k) (cut : k*(z-1) < b) :
    ∃ original, decode bs = .ok original ∧ Feasible original x ∧
      dot x original.objective = u ∧ ∀ y, Feasible original y → z ≤ dot y original.objective := by
  refine ⟨m,src,(semantic m rs eq x).mp point,price,?_⟩
  intro y feasible
  have orig := (semantic m rs eq y).mpr feasible
  exact rounded ok pos cut y ⟨orig.1,orig.2.1,join orig.2.2 (justified y feasible)⟩

end ORProof.SparseBytes
