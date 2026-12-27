/- Lower bounds on arbitrary linear forms over one decoded model.
   Each fact must cover EVERY feasible point. No restriction or incumbent
   is an admissible source for a global bound without a separate proof. -/
namespace ORProof.SparsePricing
open ORProof.SparseDual ORProof.SparseBytes

def Lower (m : Model) (c : Row) (b : Int) : Prop :=
  ∀ x, Feasible m x → b ≤ dot x c

def Sources (m : Model) (rs : Rows) : Prop :=
  ∀ x, Feasible m x → holds x rs = true

theorem source (m : Model) (ids : List (Nat × Nat))
    (_valid : ids.all (fun p => p.1 < m.rows.length) = true) :
    Sources m (pick m ids) :=
  fun x h => (picked m ids x h).2.2

theorem includeBound {m : Model} {c : Row} {b : Int} {rs : Rows} (w : Nat)
    (prior : Lower m c b) (rest : Sources m rs) :
    Sources m ((w, (0,b) :: scale (-1) c) :: rs) := by
  intro x hx
  have e := prior x hx
  have t := rest x hx
  simp only [holds,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at t ⊢
  refine ⟨?_,t⟩
  rw [dot,scaled,hx.1,Int.mul_one]
  omega

-- All residuals must cancel, including the objective offset and every
-- variable outside the proposed decomposition. k is an exact denominator.
private theorem roundAt {rs : Rows} {c : Row} {k num z : Int}
    (cancelled : cert rs c k num = true) (positive : 0 < k) (cut : k*(z-1) < num)
    (x : Point) (unit : x 0 = 1) (sat : holds x rs = true) : z ≤ dot x c := by
  have h := bound cancelled x sat
  rw [unit,Int.mul_one] at h
  by_cases ok : z ≤ dot x c
  · exact ok
  have e := Int.mul_le_mul_of_nonneg_left (show dot x c ≤ z-1 by omega) (Int.le_of_lt positive)
  omega

theorem combine {m : Model} {rs : Rows} (c : Row) (k num z : Int)
    (src : Sources m rs) (cancelled : cert rs c k num = true)
    (positive : 0 < k) (cut : k*(z-1) < num) : Lower m c z :=
  fun x hx => roundAt cancelled positive cut x hx.1 (src x hx)

def opposite (g : Row) : Row := (0,1) :: scale (-1) g

def Conditional (m : Model) (g c : Row) (b : Int) : Prop :=
  ∀ x, Feasible m x → dot x g ≤ 0 → b ≤ dot x c

theorem conditional {m : Model} {rs : Rows} (g c : Row) (k num z : Int) (w : Nat)
    (src : Sources m rs) (cancelled : cert ((w,g)::rs) c k num = true)
    (positive : 0 < k) (cut : k*(z-1) < num) : Conditional m g c z := by
  intro x hx h
  apply roundAt cancelled positive cut x hx.1
  simp only [holds,List.all_cons,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨h,src x hx⟩

theorem cover {m : Model} {g c : Row} {z : Int}
    (valid : g.all (fun p => p.1 ≤ m.names.length) = true)
    (left : Conditional m g c z) (right : Conditional m (opposite g) c z) : Lower m c z := by
  intro x hx
  by_cases h : dot x g ≤ 0
  · exact left x hx h
  · apply right x hx
    rw [opposite,dot,scaled,hx.1]
    omega

def point (xs : List Int) : Point
  | 0 => 1
  | j+1 => xs[j]?.getD 0

def primal (m : Model) (xs : List Int) (v : Int) : Bool :=
  xs.length == m.names.length &&
  m.rows.all (fun r => decide (dot (point xs) r ≤ 0)) &&
  dot (point xs) m.objective == v

theorem recover {m : Model} {xs : List Int} {v : Int} (p : primal m xs v = true) :
    Feasible m (point xs) ∧ dot (point xs) m.objective = v := by
  simp only [primal,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at p
  exact ⟨⟨rfl,p.1.2⟩,p.2⟩

theorem optimal {bs : List Nat} {m : Model} {xs : List Int} {v : Int}
    (src : decode bs = .ok m) (p : primal m xs v = true) (lower : Lower m m.objective v) :
    ∃ original, decode bs = .ok original ∧ Feasible original (point xs) ∧
      dot (point xs) original.objective = v ∧ Lower original original.objective v :=
  ⟨m,src,(recover p).1,(recover p).2,lower⟩

end ORProof.SparsePricing
