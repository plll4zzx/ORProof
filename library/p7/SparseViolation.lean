/- A failed point is not a proof that the entire model is infeasible.
   The certificate identifies one positive residual in the decoded model. -/
namespace ORProof.SparseViolation
open ORProof.SparseDual ORProof.SparseBytes ORProof.SparsePricing

structure Witness where
  index : Nat
  name : String
  side : String
  residual : Int
  deriving Lean.ToExpr, Lean.ToJson, DecidableEq

def origins (bs : List Nat) : Option (List (String × String)) := do
  let toks ← (lex bs).toOption
  let m ← (RawMps.assemble toks).toOption
  let structural := m.rules.flatMap fun (n,k) =>
    if k == "E" then [(n,"E+"),(n,"E-")] else [(n,k)]
  return structural ++ m.variables.flatMap fun v => [(v.name,"lo"),(v.name,"hi")]

def check (bs : List Nat) (m : Model) (xs : List Int) (w : Witness) : Bool :=
  match m.rows[w.index]? with
  | none => false
  | some r =>
    decide (xs.length = m.names.length) &&
    decide ((origins bs).bind (fun ns => ns[w.index]?) = some (w.name,w.side)) &&
    decide (dot (point xs) r = w.residual) && decide (0 < w.residual)

def Violated (bs : List Nat) (m : Model) (xs : List Int) (w : Witness) : Prop :=
  xs.length = m.names.length ∧
  (origins bs).bind (fun ns => ns[w.index]?) = some (w.name,w.side) ∧
  (∃ r, m.rows[w.index]? = some r ∧ dot (point xs) r = w.residual ∧ 0 < w.residual) ∧
  ¬ Feasible m (point xs)

theorem refute {bs : List Nat} {m : Model} {xs : List Int} {w : Witness}
    (ok : check bs m xs w = true) : Violated bs m xs w := by
  unfold check at ok
  cases h : m.rows[w.index]? with
  | none => simp [h] at ok
  | some r =>
    simp only [h,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨len,origin⟩,eq⟩,pos⟩ := ok
    refine ⟨len,origin,⟨r,h,eq,pos⟩,?_⟩
    intro feasible
    have bound := feasible.2 r (List.mem_of_getElem? h)
    omega

-- Untrusted witness selection. The theorem above requires a separate kernel check.
def suggest (bs : List Nat) (xs : List Int) : Option Witness := do
  let m ← (decode bs).toOption
  let ns ← origins bs
  let (r,i) ← m.rows.zipIdx.find? fun t => decide (0 < dot (point xs) t.1)
  let (name,side) ← ns[i]?
  return ⟨i,name,side,dot (point xs) r⟩

open Lean in
elab "readViolation " raw:str answer:str : term => do
  let .ok js := Json.parse answer.getString | throwError "invalid point JSON"
  let .ok xs := (fromJson? js : Except String (List Int)) | throwError "invalid point values"
  let some w := suggest (raw.getString.toList.map Char.toNat) xs | throwError "no violating row"
  return toExpr w

end ORProof.SparseViolation
