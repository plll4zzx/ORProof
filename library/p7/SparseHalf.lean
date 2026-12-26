/- Integer rounding on a full signed-unit model. A derived row may itself
   have arbitrary signed integer coefficients, encoded in bit planes. -/
namespace ORProof.Half
open ORProof.Frame ORProof.Packed

def Valid (t : Tree) (s : Packed.Sum) : Prop :=
  ∀ x n, Feas t n x → score x n s ≤ 0

theorem sources (t : Tree) (ts : List Term) (ids : List (List Nat)) (s : Packed.Sum)
    (tr : traceRows t ts ids) (ok : ts.all (Term.ok 1)) (eq : total 1 ts = s)
    (noPrice : fees ts = []) : Valid t s := by
  intro x n hx
  have h := batch 1 ts s ok eq x n hx.1 (traceOK t ts ids tr x n hx.2)
  rw [← charges,noPrice] at h
  simpa [cost] using h

theorem add {t : Tree} {a b : Packed.Sum} (ha : Valid t a) (hb : Valid t b) :
    Valid t (join a b) := by
  intro x n h
  rw [score_join]
  exact Int.add_nonpos (ha x n h) (hb x n h)

-- 'slack' accounts for unused nonnegative variables. Every upper
-- adjustment and every nonzero lower adjustment must be an actual row.
theorem halve {t : Tree} {a : Packed.Sum} (target : Packed.Sum) (slack : Planes)
    (src : Valid t a)
    (eq : same (plus a.p (0::target.q) 0)
      (plus (plus a.q (0::target.p) 0) slack 0))
    (rhs : 2*target.r ≤ a.r+1) : Valid t target := by
  intro x n hx
  have e := same_ok x n _ _ eq
  simp only [plus_ok,value,zero] at e
  have hs := value_nonneg hx.1 n slack
  have h := src x n hx
  unfold score at h ⊢
  omega

def multiply (w : Nat) : Planes → Planes
  | [] => []
  | p::ps => plus (times p 64 w) (0::multiply w ps) 0

theorem multiplied (x : Point) (n w : Nat) (hw : w < 2^64) (ps : Planes) :
    value x n (multiply w ps) = (w : Int) * value x n ps := by
  induction ps with
  | nil => simp [multiply,value]
  | cons p ps ih =>
    simp only [multiply,plus_ok,value,zero,times_ok _ _ _ _ _ hw,ih,Int.mul_add,
      Int.zero_add,Int.add_zero]
    rw [Int.mul_left_comm (w : Int) 2]

def weighted (w : Nat) (s : Packed.Sum) : Packed.Sum :=
  ⟨multiply w s.p,multiply w s.q,(w : Int)*s.r⟩

theorem scale {t : Tree} {s : Packed.Sum} (w : Nat) (hw : w < 2^64) (h : Valid t s) :
    Valid t (weighted w s) := by
  intro x n hx
  have e := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (w : Int) by omega) (h x n hx)
  simpa only [score,weighted,multiplied x n w hw,Int.mul_sub,Int.mul_add] using e

theorem interval {t : Tree} {ts : List Term} {n s k : Nat} {off z u : Int}
    {ordinary extra : Packed.Sum} (c : List Term) (ws : List Hit)
    (sat : Meets (binary s n) n t) (src : Sound t ts) (eq : fees ts = c)
    (price : pay s n c ws (u-off)) (base : Bound k ts ordinary)
    (added : Valid t extra) (slack : Planes) (pos : 0 < k)
    (matchAll : same (join ordinary extra).p (plus (join ordinary extra).q slack 0))
    (gap : (k : Int)*(z-off-1) < (join ordinary extra).r) :
    Interval t n s c off z u := by
  refine ⟨⟨fun i => (bitBounds _ _ _).1,sat⟩,?_,?_⟩
  · rw [paid _ _ _ _ _ price]
    omega
  · intro x h
    rw [← eq,charges]
    have b : score x n (join ordinary extra) ≤ (k : Int)*cost x n ts := by
      rw [score_join]
      have := base x n h.1 (src x n h.2)
      have := added x n h
      omega
    unfold score at b
    rw [same_ok x n _ _ matchAll,plus_ok,zero] at b
    have := value_nonneg h.1 n slack
    apply Classical.byContradiction
    intro bad
    have := Int.mul_le_mul_of_nonneg_left (show cost x n ts ≤ z-off-1 by omega)
      (show (0 : Int) ≤ (k : Int) by omega)
    omega

end ORProof.Half
