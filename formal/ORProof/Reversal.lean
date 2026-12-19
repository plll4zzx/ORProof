import Std

namespace ORProof.Reversal

abbrev Distance := Nat → Nat → Int

def walk (d : Distance) (a : Nat) : List Nat → Nat → Int
  | [], b => d a b
  | x :: xs, b => d a x + walk d x xs b

theorem join (d : Distance) (a b c : Nat) (xs ys : List Nat) :
    walk d a (xs ++ b :: ys) c = walk d a xs b + walk d b ys c := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, walk, ih x]
    omega

theorem reversed (d : Distance) (sym : ∀ a b, d a b = d b a) (a b : Nat) (xs : List Nat) :
    walk d a xs b = walk d b xs.reverse a := by
  induction xs generalizing a with
  | nil => exact sym a b
  | cons x xs ih =>
    rw [walk, List.reverse_cons, join, walk, ih x, sym a x, Int.add_comm]

theorem boundary (d : Distance) (sym : ∀ a b, d a b = d b a) (a u v b : Nat) (xs : List Nat) :
    walk d a (v :: (xs.reverse ++ [u])) b - walk d a (u :: (xs ++ [v])) b =
      d a v + d u b - d a u - d v b := by
  simp only [walk, join]
  rw [reversed d sym u v xs]
  omega

theorem permutation (pre middle post : List Nat) :
    (pre ++ middle.reverse ++ post).Perm (pre ++ middle ++ post) :=
  ((List.reverse_perm middle).append_left pre).append_right post

def allowed (n i j : Nat) : Prop := 1 ≤ i ∧ i < j ∧ j < n ∧ ¬(i = 1 ∧ j+1 = n)

def flip (x : List Nat) (i j : Nat) :=
  x.take i ++ ((x.drop i).take (j+1-i)).reverse ++ x.drop (j+1)

theorem flipPerm (x : List Nat) (i j : Nat) (h : allowed x.length i j) : (flip x i j).Perm x := by
  have eq : j+1-i+i = j+1 := by unfold allowed at h; omega
  have he : (x.drop i).drop (j+1-i) = x.drop (j+1) := by
    rw [List.drop_drop, Nat.add_comm, eq]
  unfold flip
  rw [← he]
  apply (permutation _ _ _).trans
  rw [List.append_assoc, List.take_append_drop, List.take_append_drop]

def tour (n : Nat) (x : List Nat) : Prop :=
  x.length = n ∧ x.head? = some 0 ∧ x.Nodup ∧ ∀ a ∈ x, a < n

theorem preservesTour {n i j : Nat} {x : List Nat} (hx : tour n x) (h : allowed n i j) :
    tour n (flip x i j) := by
  obtain ⟨len, first, unique, range⟩ := hx
  have perm := flipPerm x i j (len.symm ▸ h)
  refine ⟨perm.length_eq.trans len, ?_, perm.nodup_iff.mpr unique, ?_⟩
  · cases i with
    | zero => exact False.elim (by unfold allowed at h; omega)
    | succ i =>
      cases x with
      | nil => simp at first
      | cons a xs => simpa [flip] using first
  · exact fun a ha => range a (perm.mem_iff.mp ha)

def cost (d : Distance) (x : List Nat) : Int := walk d 0 x.tail 0

theorem walkNonnegative (d : Distance) (h : ∀ a b, 0 ≤ d a b) (a b : Nat) (xs : List Nat) :
    0 ≤ walk d a xs b := by
  induction xs generalizing a with
  | nil => exact h _ _
  | cons x xs ih => exact Int.add_nonneg (h _ _) (ih x)

theorem decreases (d : Distance) (h : ∀ a b, 0 ≤ d a b) (x y : List Nat)
    (better : cost d y < cost d x) : (cost d y).toNat < (cost d x).toNat := by
  have hy : 0 ≤ cost d y := walkNonnegative d h 0 0 y.tail
  omega

theorem inheritBound {d : Distance} {x y : List Nat} {scale limit : Int}
    (nonnegative : 0 ≤ scale) (better : cost d y ≤ cost d x)
    (before : scale * cost d x ≤ limit) : scale * cost d y ≤ limit :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_left better nonnegative) before

def localMin (d : Distance) (n : Nat) (x : List Nat) : Prop :=
  ∀ i j : Fin n, allowed n i.val j.val → cost d x ≤ cost d (flip x i.val j.val)

end ORProof.Reversal
