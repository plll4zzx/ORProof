/- Byte offsets are zero based. A span excludes the LF before the next span.
   Joining two spans must consume exactly that byte and preserve the cursor. -/
namespace ORProof.SparseSpan
open ORProof.SparseBytes ORProof.SparseBlocks ORProof.SparseStream

structure Span (lo hi : Nat) (bs : List Nat) (ts : List (List String)) : Prop where
  size : lo + bs.length = hi
  tokens : lex bs = .ok ts

theorem leaf {lo hi : Nat} {bs data : List Nat} {ts : List (List String)}
    (size : lo + bs.length = hi) (bind : bs = data) (parsed : lex data = .ok ts) :
    Span lo hi bs ts :=
  ⟨size, bind.symm ▸ parsed⟩

theorem stitch {a b c : Nat} {xs ys : List Nat} {s t : List (List String)}
    (l : Span a b xs s) (r : Span (b+1) c ys t) :
    Span a c (link xs ys) (s ++ t) := by
  refine ⟨?_,tokenJoin _ _ _ _ l.tokens r.tokens⟩
  rw [link,List.length_append,List.length_cons,← Nat.add_assoc,l.size,
    Nat.add_comm ys.length,← Nat.add_assoc,r.size]

structure Run (lo hi : Nat) (bs : List Nat) (ts : List (List String)) (q p : Cursor) : Prop
    extends Span lo hi bs ts where
  step : Segment ts q p

theorem merge {a b c : Nat} {xs ys : List Nat} {s t : List (List String)} {q r p : Cursor}
    (l : Run a b xs s q r) (h : Run (b+1) c ys t r p) :
    Run a c (link xs ys) (s ++ t) q p :=
  ⟨stitch l.toSpan h.toSpan,SparseStream.join l.step h.step⟩

theorem fromStart {n : Nat} {bs : List Nat} {ts : List (List String)} {p : Cursor}
    (h : Run 0 n bs ts initial p) :
    bs.length = n ∧ lex bs = .ok ts ∧ Prefix ts p :=
  ⟨by simpa using h.size,h.tokens,h.step [] start⟩

-- Use the same synchronous auxiliary-lemma check as decide +kernel.
-- Reflexivity on the RHS has the target type only if the kernel can reduce
-- the two sides to definitionally equal expressions. No native evaluation.
open Lean Meta Elab Tactic in
elab "spanRefl" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, _, rhs) := t.eq? | throwError "expected equality"
  if t.hasFVar || t.hasMVar then throwError "expected closed equality"
  let pf ← mkEqRefl rhs
  let name ← withOptions (Elab.async.set · false) do
    mkAuxLemma [] t pf
  g.assign (mkConst name)
  replaceMainGoal []

end ORProof.SparseSpan

namespace ORProof.SparseSpan
open ORProof.SparseRecords

-- A proposal only. Each use still proves byte equality and the lexical premise.
private def suggest (s : String) : Record := Id.run do
  let mut gap := 0
  let mut parts : Record := []
  for w in (s.splitOn " ").drop 1 do
    if w == "" then
      gap := gap+1
    else
      parts := (gap,w) :: parts
      gap := 0
  if gap > 0 then
    parts := (gap-1,"") :: parts
  return parts.reverse

open Lean in
elab "recordTerms " s:str : term => do
  return toExpr ((s.getString.splitOn "\n").map suggest)

end ORProof.SparseSpan
