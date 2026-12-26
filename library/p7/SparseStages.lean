/- Intermediate values are proposed by the elaborator. Every edge in the
   reduction is proved in the kernel against the same decode function. -/
namespace ORProof.SparseStages
open ORProof.RawMps ORProof.SparseBytes

open Lean in
private def byteTerm : Nat → List Nat → Expr
  | 0, xs => toExpr xs
  | n+1, xs =>
    if xs.length ≤ 512 then toExpr xs else
    let mid := xs.length / 2
    mkApp3 (mkConst ``List.append [levelZero]) (mkConst ``Nat)
      (byteTerm n (xs.take mid)) (byteTerm n (xs.drop mid))

open Lean in
elab "byteTermOf " raw:str : term => do
  pure (byteTerm 32 (raw.getString.toList.map Char.toNat))

theorem linkEq {a b c d : List Nat} (h : a = b) (g : c = d) :
    ORProof.SparseBlocks.link a c = ORProof.SparseBlocks.link b d := by cases h; cases g; rfl

def checkpoint {α β : Type} (p : RawMps.Parser α β) (ls : List (List String)) (n : Nat) :=
  (ls.take n).foldlM p.step p.start

theorem advance {α β : Type} (p : RawMps.Parser α β) (ls : List (List String))
    (i n : Nat) (a b : α) (prev : checkpoint p ls i = .ok a)
    (step : ((ls.drop i).take n).foldlM p.step a = .ok b) :
    checkpoint p ls (i+n) = .ok b := by
  unfold checkpoint at *
  rw [List.take_add,List.foldlM_append,prev]
  exact step

theorem closeParser {α β : Type} (p : RawMps.Parser α β) (ls : List (List String))
    (n : Nat) (a : α) (b : β) (prev : checkpoint p ls n = .ok a)
    (enough : ls.length ≤ n) (final : p.finish a = .ok b) : p.run ls = .ok b := by
  unfold checkpoint at prev
  rw [List.take_of_length_le enough] at prev
  unfold RawMps.Parser.run
  rw [prev]
  exact final

open Lean in
private def propose (raw stage : String) (n : Nat) : Except String Expr := do
  let lines := tokenize raw
  if stage == "sectionsState" then return toExpr (← checkpoint sectionParser lines n)
  let s ← sections lines
  if stage == "sections" then return toExpr s
  if stage == "rulesState" then return toExpr (← checkpoint ruleParser s.rows n)
  let r ← readRules s.rows
  if stage == "rules" then return toExpr r
  if stage == "columns" then return toExpr (← readCols r (s.cols.take n))
  if stage == "valuesState" then return toExpr (← checkpoint (valueParser r) s.rhs n)
  let c ← readCols r s.cols
  if stage == "values" then return toExpr (← readValues r s.rhs)
  if stage == "limitsState" then return toExpr (← checkpoint (limitParser c) s.bounds n)
  let b ← readLimits c s.bounds
  if stage == "limits" then return toExpr b
  let l ← makeLayout s r c (← readValues r s.rhs) b
  if stage == "coefficients" then
    return toExpr (((entries l).take n).foldl insertColumn (⟨.empty,[],1⟩ : Coefficients))
  throw "unknown stage"

open Lean in
elab "stageData " raw:str stage:str n:num : term => do
  match propose raw.getString stage.getString n.getNat with
  | .ok e => pure e
  | .error msg => throwError "stage proposal failed: {msg}"

def col0 : Cols := ⟨[],.empty,.empty,false⟩
def coeff0 : Coefficients := ⟨.empty,[],1⟩

def partialCols (s : Sections) (r : Rules) (i : Nat) := readCols r (s.cols.take i)

theorem moreCols (s : Sections) (r : Rules) (i n : Nat) (a b : Cols)
    (prev : partialCols s r i = .ok a)
    (step : ((s.cols.drop i).take n).foldlM (addColumn r.names) a = .ok b) :
    partialCols s r (i+n) = .ok b := by
  unfold partialCols readCols at *
  rw [List.take_add,List.foldlM_append,prev]
  exact step

theorem allCols (s : Sections) (r : Rules) (n : Nat) (c : Cols)
    (h : partialCols s r n = .ok c) (enough : s.cols.length ≤ n) : readCols r s.cols = .ok c := by
  unfold partialCols at h
  rwa [List.take_of_length_le enough] at h

theorem assembled (lines : List (List String)) (s : Sections) (r : Rules) (c : Cols)
    (v : List (String × Int)) (b : Limits) (m : Layout)
    (hs : sections lines = .ok s) (hr : readRules s.rows = .ok r)
    (hc : readCols r s.cols = .ok c) (mark : c.marked = false)
    (hv : readValues r s.rhs = .ok v) (hb : readLimits c s.bounds = .ok b)
    (hm : makeLayout s r c v b = .ok m) : assemble lines = .ok m := by
  simp only [assemble,hs,Except.bind,bind,pure,hr,hc,mark,hv,hb,hm,Bool.false_eq_true,↓reduceIte]
  rfl

def partialMatrix (l : Layout) (i : Nat) :=
  ((entries l).take i).foldl insertColumn (⟨.empty,[],1⟩ : Coefficients)

theorem moreMatrix (l : Layout) (i n : Nat) (a b : Coefficients)
    (prev : partialMatrix l i = a)
    (step : (((entries l).drop i).take n).foldl insertColumn a = b) :
    partialMatrix l (i+n) = b := by
  unfold partialMatrix at *
  rw [List.take_add,List.foldl_append,prev,step]

theorem compiled (l : Layout) (n : Nat) (a : Coefficients) (m : Model)
    (h : partialMatrix l n = a) (enough : (entries l).length ≤ n)
    (direction : l.direction = "minimize")
    (final : makeModel l a = m) : compile l = .ok m := by
  unfold partialMatrix at h
  rw [List.take_of_length_le enough] at h
  have eq : coefficients l = a := h
  simp [compile,direction,eq,final]
  rfl

end ORProof.SparseStages
