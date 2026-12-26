/- Append to RawMps.lean so that the proof sees its private definitions.
   No injectivity assumption about the path key is required. -/
namespace ORProof.RawMps

private theorem written {α : Type} (t : Index α) (s : String) (v : α) (k : Nat) :
    search s k (put s v k t) = some v := by
  induction t generalizing k with
  | empty => simp [put,search]
  | node n x a b c d ha hb hc hd =>
    rw [put]
    split
    · rename_i e
      simp [search,e]
    · rename_i e
      split <;> simp_all [search]

private theorem unchanged {α : Type} (t : Index α) (s q : String) (v : α)
    (k l : Nat) (different : s ≠ q) :
    search q l (put s v k t) = search q l t := by
  induction t generalizing k l with
  | empty =>
    simp [put,search,different]
    split <;> rfl
  | node n x a b c d ha hb hc hd =>
    rw [put]
    split
    · rename_i e
      have neq : n ≠ q := by simpa [eq_of_beq e] using different
      simp [search,neq]
    · split <;> simp [search,ha,hb,hc,hd]

theorem indexUpdate {α : Type} (t : Index α) (s q : String) (v : α) :
    (t.add s v).get? q = if s = q then some v else t.get? q := by
  split
  · subst q
    exact written t s v _
  · rename_i h
    exact unchanged t s q v _ _ h

end ORProof.RawMps
