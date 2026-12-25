import ORProof.Audit

namespace ORProof.SparseDual

abbrev Point := Nat → Int
abbrev Row := List (Nat × Int)
abbrev Rows := List (Nat × Row)

def dot (x : Point) : Row → Int
  | [] => 0
  | (j,a)::t => a*x j + dot x t

def holds (x : Point) (rs : Rows) := rs.all fun r => decide (dot x r.2 ≤ 0)

def valid (integer : Bool) (rs : Rows) (x : Point) :=
  0 < x 0 ∧ (integer = true → x 0 = 1) ∧ holds x rs = true

def scale (w : Int) (r : Row) : Row := r.map fun (j,a) => (j,w*a)

def total (rs : Rows) : Row := rs.flatMap fun (w,r) => scale w r

theorem append (x : Point) (r s : Row) : dot x (r ++ s) = dot x r + dot x s := by
  induction r with
  | nil => simp [dot]
  | cons a r ih => cases a; simp [dot,ih,Int.add_assoc]

theorem scaled (x : Point) (w : Int) (r : Row) : dot x (scale w r) = w * dot x r := by
  induction r with
  | nil => simp [scale,dot]
  | cons a r ih =>
    cases a
    unfold scale at *
    simp only [List.map_cons,dot,ih,Int.mul_add,Int.mul_assoc]

theorem weighted (x : Point) (rs : Rows) (h : holds x rs = true) : dot x (total rs) ≤ 0 := by
  induction rs with
  | nil => exact Int.le_refl 0
  | cons a rs ih =>
    rcases a with ⟨w,r⟩
    simp only [holds,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    change dot x (scale w r ++ total rs) ≤ 0
    rw [append,scaled]
    exact Int.add_nonpos (Int.mul_nonpos_of_nonneg_of_nonpos (by omega) h.1) (ih h.2)

theorem perm (x : Point) {a b : Row} (h : a.Perm b) : dot x a = dot x b := by
  induction h with
  | nil => rfl
  | cons a _ ih => cases a; simp [dot,ih]
  | swap a b => cases a; cases b; simp only [dot]; omega
  | trans _ _ h g => exact h.trans g

def cancel (i : Nat) (s : Int) : Row → Bool
  | [] => decide (s = 0)
  | (j,a)::t => if i = j then cancel j (s+a) t else decide (s = 0) && cancel j a t

theorem cancelled (x : Point) (r : Row) (i : Nat) (s : Int)
    (h : cancel i s r = true) : s*x i + dot x r = 0 := by
  induction r generalizing i s with
  | nil => simp [cancel] at h; simp [h,dot]
  | cons a t ih =>
    rcases a with ⟨j,b⟩
    rw [cancel] at h
    split at h
    · subst i
      have := ih j (s+b) h
      rw [Int.add_mul] at this
      rw [dot]; omega
    · simp at h
      simpa [h.1,dot] using ih j b h.2

def splitZero : Nat → Nat → Row → Bool
  | 0,_,r => cancel 0 0 r
  | n+1,k,r =>
    let pick := fun a : Nat × Int => decide (a.1 / k % 2 = 0)
    cancel 0 0 r || (splitZero n (2*k) (r.filter pick) &&
      splitZero n (2*k) (r.filter fun a => !pick a))

theorem vanishes (x : Point) (n k : Nat) (r : Row) (h : splitZero n k r = true) :
    dot x r = 0 := by
  induction n generalizing k r with
  | zero => simpa using cancelled x r 0 0 h
  | succ n ih =>
    simp only [splitZero,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h|⟨a,b⟩
    · simpa using cancelled x r 0 0 h
    · let pick := fun a : Nat × Int => decide (a.1 / k % 2 = 0)
      rw [← perm x (List.filter_append_perm pick r),append,ih _ _ a,ih _ _ b]
      rfl

-- Column zero is the positive common denominator. All residuals are ≤ 0.
def cert (rs : Rows) (c : Row) (k b : Int) :=
  splitZero 20 1 ((0,-b) :: (scale k c ++ total rs))

theorem bound {rs : Rows} {c : Row} {k b : Int} (proof : cert rs c k b = true)
    (x : Point) (h : holds x rs = true) : b*x 0 ≤ k*dot x c := by
  unfold cert at proof
  have e := vanishes x 20 1 _ proof
  rw [dot,append,scaled,Int.neg_mul] at e
  have := weighted x rs h
  omega

theorem rounded {rs : Rows} {c : Row} {k b z : Int} (proof : cert rs c k b = true)
    (pos : 0 < k) (cut : k*(z-1) < b)
    (x : Point) (h : valid true rs x) : z ≤ dot x c := by
  have e := bound proof x h.2.2
  rw [h.2.1 rfl,Int.mul_one] at e
  apply Classical.byContradiction
  intro bad
  have := Int.mul_le_mul_of_nonneg_left (show dot x c ≤ z-1 by omega) (Int.le_of_lt pos)
  omega

theorem impossible {rs : Rows} {b : Int} (proof : cert rs [] 0 b = true)
    (pos : 0 < b) (integer : Bool) (x : Point) : ¬valid integer rs x := by
  intro h
  have e := bound proof x h.2.2
  have := Int.mul_pos pos h.1
  rw [Int.zero_mul] at e
  omega

theorem join {x : Point} {a b : Rows} (ha : holds x a = true) (hb : holds x b = true) :
    holds x (a ++ b) = true := by simp [holds] at *; exact ⟨ha,hb⟩


def move (x v : Point) (t : Int) : Point := fun i => x i + t*v i

theorem along (x v : Point) (t : Int) (r : Row) :
    dot (move x v t) r = dot x r + t*dot v r := by
  induction r with
  | nil => simp [dot]
  | cons a r ih =>
    cases a
    simp only [dot,ih,move,Int.mul_add,Int.mul_left_comm]
    omega

theorem escape {integer : Bool} {rs : Rows} {cost : Row} {x v : Point}
    (hx : valid integer rs x) (hv : holds v rs = true)
    (anchor : v 0 = 0) (down : dot v cost < 0) :
    ∀ t : Int, 0 ≤ t → valid integer rs (move x v t) ∧
      move x v t 0 = x 0 ∧ dot (move x v t) cost ≤ dot x cost - t := by
  intro t ht
  have eq : move x v t 0 = x 0 := by simp [move,anchor]
  refine ⟨⟨by rw [eq]; exact hx.1, by rw [eq]; exact hx.2.1, ?_⟩,eq,?_⟩
  · have ok := hx.2.2
    simp only [holds,List.all_eq_true,decide_eq_true_eq] at ok hv ⊢
    intro r hr
    rw [along]
    exact Int.add_nonpos (ok r hr) (Int.mul_nonpos_of_nonneg_of_nonpos ht (hv r hr))
  · rw [along]
    have := Int.mul_le_mul_of_nonneg_left (show dot v cost ≤ -1 by omega) ht
    omega

end ORProof.SparseDual
