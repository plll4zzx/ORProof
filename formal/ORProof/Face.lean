import ORProof.SymbolicMap

/- Homogeneous coordinates d :: x represent x / d, d > 0.  Each active
   slack is a row of integer coefficients, with its constant first. -/
namespace ORProof.Face
open Semantics SymbolicMap

def combine (width : Nat) : Point → List Point → Point
  | k :: ks, r :: rs =>
    let tail := combine width ks rs
    if k == 0 then tail else axpy k r tail
  | _, _ => List.replicate width 0

def nonnegative (rs : List Point) (x : Point) := ∀ r ∈ rs, 0 ≤ dot r x
def tight (rs : List Point) (x : Point) := ∀ r ∈ rs, dot r x = 0

theorem eval (width : Nat) (k : Int) (ks r x : Point) (rs : List Point) :
    dot (combine width (k :: ks) (r :: rs)) x =
      k * dot r x + dot (combine width ks rs) x := by
  by_cases h : k = 0 <;> simp [combine, h, axpy_dot]

theorem vanishes (width : Nat) (ks x : Point) (rs : List Point) (h : tight rs x) :
    dot (combine width ks rs) x = 0 := by
  induction ks generalizing rs with
  | nil => simp [combine, zero_dot]
  | cons k ks ih =>
    cases rs with
    | nil => simp [combine, zero_dot]
    | cons r rs =>
      rw [eval, h r (by simp), ih rs (fun u hu => h u (List.mem_cons_of_mem r hu))]
      simp

theorem equality (width : Nat) (w x : Point) (rs : List Point)
    (size : w.length = rs.length) (pos : ∀ k ∈ w, 0 < k)
    (h : nonnegative rs x) :
    0 ≤ dot (combine width w rs) x ∧
    (dot (combine width w rs) x = 0 → tight rs x) := by
  induction w generalizing rs with
  | nil =>
    cases rs <;> simp_all [combine, zero_dot, tight]
  | cons k ks ih =>
    cases rs with
    | nil => simp at size
    | cons r rs =>
      have tail := ih rs (by simpa using size) (fun a ha => pos a (List.mem_cons_of_mem k ha))
        (fun a ha => h a (List.mem_cons_of_mem r ha))
      have hr := h r (by simp)
      have pk := pos k (by simp)
      have first := Int.mul_nonneg (Int.le_of_lt pk) hr
      rw [eval]
      refine ⟨Int.add_nonneg first tail.1, ?_⟩
      intro hz a ha
      rcases List.mem_cons.mp ha with rfl | ht
      · by_cases hn : dot a x = 0
        · exact hn
        have := Int.mul_pos pk (show 0 < dot a x by omega)
        omega
      · exact tail.2 (by omega) a ht

theorem active (n : Nat) (w cost : Point) (rs : List Point)
    (size : w.length = rs.length) (pos : w.all (fun k => decide (0 < k)) = true)
    (link : combine (n+1) w rs = cost) (d : Int) (x : Point)
    (h : nonnegative rs (d :: x)) (hc : dot cost (d :: x) = 0) :
    tight rs (d :: x) := by
  rw [← link] at hc
  exact (equality (n+1) w _ rs size (fun k hk => of_decide_eq_true
    (List.all_eq_true.mp pos k hk)) h).2 hc

theorem coordinate (n j : Nat) (rs : List Point) (ks : Point) (a b : Int)
    (ok : combine (n+1) ks rs = (-a) :: (e n j).map (b * ·))
    (d : Int) (x : Point) (h : tight rs (d :: x)) :
    b * x[j]?.getD 0 = a * d := by
  have hz := vanishes (n+1) ks _ rs h
  rw [ok, dot, scale_dot, unit_dot, Int.neg_mul] at hz
  omega

theorem inconsistent (n : Nat) (rs : List Point) (ks : Point) (a : Int)
    (pos : 0 < a) (ok : combine (n+1) ks rs = a :: List.replicate n 0)
    (d : Int) (hd : 0 < d) (x : Point) (h : tight rs (d :: x)) : False := by
  have hz := vanishes (n+1) ks _ rs h
  rw [ok, dot, zero_dot] at hz
  have := Int.mul_pos pos hd
  omega

end ORProof.Face
