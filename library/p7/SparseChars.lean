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

theorem mappedSize (lo hi : Nat) (s : String) (ok : lo + s.toList.length = hi) :
    lo + (s.toList.map Char.toNat).length = hi := by
  rw [List.length_map,ok]

end ORProof.SparseRecords
