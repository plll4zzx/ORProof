/- Each prefix covers the same number of decoded and packed rows. Closing
   both lengths prevents omission of even a zero-multiplier suffix. -/
namespace ORProof.Frame
open ORProof.SparseDual (Row)
open ORProof.SparseBytes
open ORProof.Packed

theorem appendLines (n : Nat) (a b : List Line) (r s : List Row)
    (l : equalLines n a r) (h : equalLines n b s) :
    equalLines n (a ++ b) (r ++ s) := by
  induction a generalizing r with
  | nil => cases r with
    | nil => exact h
    | cons => contradiction
  | cons x xs ih =>
    rcases r with _|⟨y,r⟩
    · contradiction
    rcases y with _|⟨⟨j,c⟩,ys⟩
    · contradiction
    cases j
    case succ => contradiction
    simp only [List.cons_append,equalLines,Bool.and_eq_true] at l ⊢
    exact ⟨l.1,ih _ l.2⟩

def prefixOK (n : Nat) (t : Tree) (m : Model) (i : Nat) :=
  equalLines n ((contents t).take i) (m.rows.take i)

theorem moreLines (n : Nat) (t : Tree) (m : Model) (i k : Nat)
    (prev : prefixOK n t m i)
    (step : equalLines n (((contents t).drop i).take k) ((m.rows.drop i).take k)) :
    prefixOK n t m (i+k) := by
  unfold prefixOK
  rw [List.take_add,List.take_add]
  exact appendLines _ _ _ _ _ prev step

theorem closeLines {n : Nat} {t : Tree} {m : Model} {i : Nat}
    (h : prefixOK n t m i) (l : (contents t).length = i) (r : m.rows.length = i) :
    equalLines n (contents t) m.rows := by
  unfold prefixOK at h
  rwa [List.take_of_length_le (Nat.le_of_eq l),List.take_of_length_le (Nat.le_of_eq r)] at h

theorem finishLink {m : Model} {n base : Nat} {t : Tree} {c : List Term} {off : Int}
    (rows : equalLines n (contents t) m.rows)
    (order : m.names.length = n) (bounds : (List.range n).all (domain m.rows.toArray base))
    (offset : m.objective.head? = some (0,off)) (prices : priceMatch c n m.objective.tail) :
    aligned m t n base c off := by
  simp [aligned,order,bounds,rows,offset,prices]

end ORProof.Frame
