/- Compare the original character lists once, before mapping to bytes.
   The byte theorem still mentions the original string and all line feeds. -/
namespace ORProof.SparseRecords
open ORProof.SparseBlocks

def characters : List Record → List Char
  | [] => []
  | [r] => text r
  | r :: s :: rs => text r ++ '\n' :: characters (s::rs)

theorem asBytes (rs : List Record) :
    (characters rs).map Char.toNat = bytes rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases rs with
    | nil => rfl
    | cons s rest =>
      rw [characters,List.map_append,List.map_cons,ih]
      rfl

theorem bindChars (s : String) (rs : List Record)
    (ok : s.toList = characters rs) : s.toList.map Char.toNat = bytes rs := by
  rw [ok,asBytes]

-- Splitting at a record boundary removes exactly one LF. Put it back on
-- both sides before using the concatenated records for scanning and sizing.
theorem joinBytes (xs ys : List Record) (hx : xs ≠ []) (hy : ys ≠ []) :
    link (bytes xs) (bytes ys) = bytes (xs ++ ys) := by
  induction xs with
  | nil => contradiction
  | cons r rs ih =>
    cases rs with
    | nil =>
      cases ys with
      | nil => contradiction
      | cons => rfl
    | cons s tail =>
      have rest := ih (by simp)
      rw [List.cons_append] at rest
      rw [List.cons_append,List.cons_append,bytes,bytes,← rest]
      simp [link,List.append_assoc]

theorem bindPair (a b : String) (xs ys : List Record)
    (hx : xs ≠ []) (hy : ys ≠ [])
    (left : a.toList = characters xs) (right : b.toList = characters ys) :
    link (a.toList.map Char.toNat) (b.toList.map Char.toNat) = bytes (xs ++ ys) := by
  rw [bindChars a xs left,bindChars b ys right,joinBytes xs ys hx hy]

theorem mappedSize (lo hi : Nat) (s : String) (ok : lo + s.toList.length = hi) :
    lo + (s.toList.map Char.toNat).length = hi := by
  rw [List.length_map,ok]

-- Count each declared gap, field and inter-record newline once. The equality
-- binding the original bytes is still required, including for long records.
def recordWidth : Record → Nat
  | [] => 0
  | (k,w)::r => 1 + k + w.toList.length + recordWidth r

theorem textWidth (r : Record) : (text r).length = recordWidth r := by
  induction r with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k,w⟩
    simp only [text,List.length_cons,List.length_append,List.length_replicate,ih,recordWidth]
    omega

def recordSize : List Record → Nat
  | [] => 0
  | [r] => recordWidth r
  | r :: s :: rs => recordWidth r + 1 + recordSize (s :: rs)

theorem totalWidth (rs : List Record) : (characters rs).length = recordSize rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases rs with
    | nil => exact textWidth r
    | cons s tail =>
      rw [characters,List.length_append,List.length_cons,textWidth,ih,recordSize]
      omega

theorem byteSize {raw : List Nat} {rows : List Record}
    (lo hi : Nat) (bound : raw = bytes rows) (size : lo + recordSize rows = hi) :
    lo + raw.length = hi := by
  rw [bound,← asBytes,List.length_map,totalWidth,size]

end ORProof.SparseRecords
