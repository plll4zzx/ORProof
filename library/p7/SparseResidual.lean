/- Independent leaves each emit their own residual. A parent checks its
   sparse sum, including cancellation of overlapping columns, in the kernel. -/
namespace ORProof.SparseBlocks
open ORProof.SparseDual

theorem fuse {x : Point} {k : Int} {r s : Rows} {c d i j : Row} {a b u v : Int}
    (o : Row) (left : Piece x k r c [] i a u) (right : Piece x k s d [] j b v)
    (ok : splitZero 20 1 (i ++ j ++ scale (-1) o) = true) :
    Piece x k (r ++ s) (c ++ d) [] o (a+b) (u+v) := by
  refine ⟨join left.primal right.primal,by rw [append,left.value,right.value],?_⟩
  intro y h
  have both : holds y r = true ∧ holds y s = true := by simpa [holds] using h
  have l := left.dual y both.1
  have m := right.dual y both.2
  have e := vanishes y 20 1 _ ok
  rw [append,append,scaled] at e
  rw [Int.add_mul,append,Int.mul_add]
  simp only [dot] at l m ⊢
  omega

end ORProof.SparseBlocks
