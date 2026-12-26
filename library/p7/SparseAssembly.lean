namespace ORProof.SparseStream
open ORProof.RawMps ORProof.SparseBytes
open ORProof.Semantics (Variable)

abbrev ColEntry := String × List (String × Int)

private def variableStep (b : Limits) (col : ColEntry) (acc : List Variable) :
    Except String (ForInStep (List Variable)) := do
  let (x,_) := col
  unless b.integers.has x do throw "continuous column"
  let some hi := b.upper.get? x | throw "missing upper bound"
  let lo := (b.lower.get? x).getD 0
  if hi < lo then throw "inconsistent bounds"
  return .yield (⟨x,lo,hi⟩ :: acc)

def assembleLayout (q : Cursor) (vars : List Variable) : Layout :=
  ⟨q.dir,vars,q.cols.matrix.reverse,q.rules.rules.reverse,q.vals.values,q.rules.obj⟩

private theorem loopLayout (q : Cursor) (phase : q.phase = .done)
    (objective : q.rules.obj ≠ "") (closed : q.cols.marked = false) :
    finish q = (do
      let acc ← forIn q.cols.matrix.reverse [] (variableStep q.lim.limits)
      return assembleLayout q acc.reverse) := by
  simp only [finish,blank,sectionParser,phase,ruleParser,closed,
    objective, bne_iff_ne,beq_iff_eq, Bool.false_eq_true, ↓reduceIte,
    Bind.bind,Except.bind,Pure.pure,Except.pure]
  rfl

def variablesOK (b : Limits) : List ColEntry → List Variable → Bool
  | [],[] => true
  | col::cols,v::vs =>
    b.integers.has col.1 && b.upper.get? col.1 == some v.hi &&
    (b.lower.get? col.1).getD 0 == v.lo && decide (v.lo ≤ v.hi) &&
    col.1 == v.name && variablesOK b cols vs
  | _,_ => false

private theorem runVariables {b : Limits} {cols : List ColEntry} {vs : List Variable}
    (ok : variablesOK b cols vs) (acc : List Variable) :
    forIn cols acc (variableStep b) = .ok (vs.reverse ++ acc) := by
  induction cols generalizing vs acc with
  | nil => cases vs <;> first | rfl | contradiction
  | cons col cols ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      simp only [variablesOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨⟨typed,upper⟩,lower⟩,le⟩,name⟩,rest⟩ := ok
      have step : variableStep b col acc = .ok (.yield (v::acc)) := by
        rcases col with ⟨x,es⟩
        dsimp only at typed upper lower name
        subst x
        have nl : ¬ v.hi < v.lo := by omega
        simp [variableStep,typed,upper,lower,nl]
        rfl
      rw [List.forIn_cons,step,List.reverse_cons,List.append_assoc]
      exact ih rest (v::acc)

private theorem appendVariables {b : Limits} {cs ds : List ColEntry} {vs ws : List Variable}
    (a : variablesOK b cs vs) (z : variablesOK b ds ws) :
    variablesOK b (cs ++ ds) (vs ++ ws) := by
  induction cs generalizing vs with
  | nil => cases vs <;> first | exact z | contradiction
  | cons c cs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      rw [variablesOK,Bool.and_eq_true] at a
      exact Bool.and_eq_true_iff.mpr ⟨a.1,ih a.2⟩

def vars (l : Layout) (i k : Nat) := (l.variables.drop i).take k

def VarPiece (q : Cursor) (l : Layout) (i k : Nat) (ns : List String) : Prop :=
  variablesOK q.lim.limits ((q.cols.matrix.reverse.drop i).take k) (vars l i k) ∧
  (vars l i k).map Variable.name = ns

theorem varJoin {q : Cursor} {l : Layout} {i j k : Nat} {a b : List String}
    (x : VarPiece q l i j a) (y : VarPiece q l (i+j) k b) :
    VarPiece q l i (j+k) (a ++ b) := by
  unfold VarPiece vars at *
  rw [List.take_add,List.take_add,List.drop_drop,List.drop_drop,List.map_append,x.2,y.2]
  exact ⟨appendVariables x.1 y.1,rfl⟩

theorem varClose {q : Cursor} {vs : List Variable} {n : Nat} {ns : List String}
    (h : VarPiece q (assembleLayout q vs) 0 n ns)
    (extent : q.cols.matrix.length = n ∧ vs.length = n)
    (phase : q.phase = .done) (objective : q.rules.obj ≠ "") (closed : q.cols.marked = false) :
    finish q = .ok (assembleLayout q vs) ∧ vs.map Variable.name = ns := by
  have len : q.cols.matrix.reverse.length ≤ n := by simp [extent.1]
  simp only [VarPiece,vars,assembleLayout,List.drop_zero,List.take_of_length_le len,
    List.take_of_length_le (Nat.le_of_eq extent.2)] at h
  refine ⟨?_,h.2⟩
  rw [loopLayout q phase objective closed,runVariables h.1 []]
  simp only [List.append_nil,Bind.bind,Except.bind,List.reverse_reverse]
  rfl

open ORProof.SparseDual (Row)

private def rhs (l : Layout) : RawMps.Index Int := Id.run do
  let mut out : RawMps.Index Int := .empty
  for (r,v) in l.values do out := out.add r v
  return out

private def residual (index : RawMps.Index Int) (c : Coefficients) (n : String) : Row :=
  (0,-((index.get? n).getD 0)) :: (c.byName.get? n).getD []

private def expand (index : RawMps.Index Int) (c : Coefficients) : String × String → List Row :=
  fun (n,k) =>
    let r := residual index c n
    if k == "E" then [r,negate r] else if k == "G" then [negate r] else [r]

def RowPiece (l : Layout) (c : Coefficients) (i k : Nat) (rs : List Row) : Prop :=
  ((l.rules.drop i).take k).flatMap (expand (rhs l) c) = rs

theorem rowJoin {l : Layout} {c : Coefficients} {i j k : Nat} {a b : List Row}
    (left : RowPiece l c i j a) (right : RowPiece l c (i+j) k b) :
    RowPiece l c i (j+k) (a ++ b) := by
  unfold RowPiece at *
  rw [List.take_add,List.drop_drop,List.flatMap_append,left,right]

def assembleModel (l : Layout) (c : Coefficients) (ns : List String) (rows : List Row) :
    Model := ⟨ns,rows ++ c.bounds.reverse,residual (rhs l) c l.objective⟩

theorem rowClose {l : Layout} {c : Coefficients} {k : Nat} {rs : List Row} {ns : List String}
    (h : RowPiece l c 0 k rs) (len : l.rules.length = k)
    (names : l.variables.map Variable.name = ns) :
    makeModel l c = assembleModel l c ns rs := by
  unfold RowPiece at h
  rw [List.drop_zero,List.take_of_length_le (Nat.le_of_eq len)] at h
  rw [← names,← h]
  rfl


/- Only the current parser or matrix accumulator is live in the producer.
   The proposal refers to separate kernel definitions, never to an unchecked
   theorem. A bad field must still be rejected by the corresponding edge. -/
structure Proposal where
  states : List Cursor
  variables : List Variable
  matrices : List Coefficients
  rows : List (List Row)

def Proposal.atStep (p : Proposal) (i : Nat) : Cursor := p.states[i]?.getD initial
def Proposal.matrix (p : Proposal) (i : Nat) : Coefficients := p.matrices[i]?.getD emptyMatrix
def Proposal.batch (p : Proposal) (i : Nat) : List Row := p.rows[i]?.getD []

open Lean in
private def checkpointExpr {α : Type} [ToExpr α] (a : α) : MetaM Expr := do
  let name ← mkFreshUserName `mpsCheckpoint
  Meta.mkAuxDefinition name (toTypeExpr α) (ShareCommon.shareCommon (toExpr a)) (compile := false)

-- The parser prepends declarations and RHS entries. Only the active
-- column may still grow. Keep the closed suffix of the matrix shared.
private def restoreFields (q : Cursor) (names : RawMps.Index Bool)
    (rs : List (String × String)) (matrix : List ColEntry)
    (rhsValues : List (String × Int)) : Cursor :=
  { q with
    rules := {q.rules with names := names, rules := rs}
    cols := {q.cols with matrix := matrix}
    vals := {q.vals with values := rhsValues} }

open Lean in
private def extendList {α : Type} [ToExpr α] (prefixRows : List α) (suffix : Expr) :
    MetaM Expr := do
  if prefixRows.isEmpty then return suffix
  let mut result := suffix
  for item in prefixRows.reverse do
    result := mkApp3 (mkConst ``List.cons [.zero]) (toTypeExpr α) (toExpr item) result
  Meta.mkAuxDefinition (← mkFreshUserName `mpsCons)
    (toTypeExpr (List α)) (ShareCommon.shareCommon result) (compile := false)

open Lean in
def stateTerms (chunks : Array String) : MetaM (Cursor × Expr) := do
  let mut q := initial
  let mut states := []
  let mut rs := toExpr ([] : List (String × String))
  let mut names := toExpr q.rules.names
  let mut closed := toExpr ([] : List ColEntry)
  let mut vals := toExpr ([] : List (String × Int))
  for chunk in chunks do
    match feed q (tokenize chunk) with
    | .error msg => throwError "stream checkpoint: {msg}"
    | .ok state =>
      let count := state.rules.rules.length - q.rules.rules.length
      rs ← extendList (state.rules.rules.take count) rs
      if count > 0 || state.rules.obj != q.rules.obj then
        names ← checkpointExpr state.rules.names
      let tail := state.cols.matrix.drop 1
      closed ← extendList (tail.take (tail.length - (q.cols.matrix.length - 1))) closed
      let matrix ← extendList (state.cols.matrix.take 1) closed
      vals ← extendList (state.vals.values.take (state.vals.values.length - q.vals.values.length)) vals
      let fields ← checkpointExpr (restoreFields state .empty [] [] [])
      let cursor := mkApp5 (mkConst ``restoreFields) fields names rs matrix vals
      states := cursor :: states
      q := state
  return (q,← Meta.mkListLit (mkConst ``Cursor) states.reverse)

open Lean in
elab "streamProposal " width:num chunks:str,+ : term => do
  let size := width.getNat
  if size == 0 then throwError "empty window"
  let (q,states) ← stateTerms (chunks.getElems.map fun s => s.getString)
  let .ok l := finish q | throwError "invalid final cursor"
  let mut c := emptyMatrix
  let mut matrices := []
  let mut rest := entries l
  while !rest.isEmpty do
    c := (rest.take size).foldl insertColumn c
    matrices := (← checkpointExpr c) :: matrices
    rest := rest.drop size
  let mut rules := l.rules
  let mut rows := []
  let emit := expand (rhs l) c
  while !rules.isEmpty do
    let batch := (rules.take size).flatMap emit
    rows := (← checkpointExpr batch) :: rows
    rules := rules.drop size
  return mkApp4 (mkConst ``Proposal.mk)
    states (← checkpointExpr l.variables)
    (← Meta.mkListLit (mkConst ``Coefficients) matrices.reverse)
    (← Meta.mkListLit (toTypeExpr (List Row)) rows.reverse)

end ORProof.SparseStream
