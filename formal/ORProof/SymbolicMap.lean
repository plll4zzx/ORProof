import ORProof.FixedMap

/- A structural certificate for affine substitutions. No enumeration of points. -/
namespace ORProof.SymbolicMap
open Semantics FixedMap

def axpy (k : Int) : List Int → List Int → List Int
  | [], b => b
  | a :: as, [] => (k*a) :: axpy k as []
  | a :: as, b :: bs => (k*a+b) :: axpy k as bs

theorem axpy_dot (k : Int) (a b x : Point) :
    dot (axpy k a b) x = k * dot a x + dot b x := by
  induction a generalizing b x with
  | nil => simp [axpy, dot]
  | cons v vs ih =>
    cases b <;> cases x <;> simp [axpy, dot, ih, Int.mul_add, Int.add_mul, Int.mul_assoc] <;> omega

def lin (n : Nat) : Point → List Coordinate → Point
  | a :: as, r :: rs =>
    let rest := lin n as rs
    if a == 0 then rest else axpy a r.coefficients rest
  | _, _ => List.replicate n 0

theorem zero_dot (n : Nat) (x : Point) : dot (List.replicate n 0) x = 0 := by
  induction n generalizing x with
  | zero => simp [dot]
  | succ n ih => cases x <;> simp [List.replicate_succ, dot, ih]

theorem substitution (n : Nat) (a x : Point) (m : List Coordinate) :
    dot a (image m x) = dot (lin n a m) x + dot a (m.map Coordinate.offset) := by
  induction a generalizing m with
  | nil => simp [lin, zero_dot, dot]
  | cons v vs ih =>
    cases m with
    | nil => simp [lin, zero_dot, image, dot]
    | cons r rs =>
      change v * (dot r.coefficients x + r.offset) + dot vs (image rs x) = _
      rw [ih]
      by_cases h : v = 0 <;> simp [lin, h, dot, axpy_dot, Int.mul_add] <;> omega

def e (n j : Nat) := List.replicate j (0 : Int) ++ 1 :: List.replicate (n-j-1) 0

theorem unit_dot (n j : Nat) (x : Point) : dot (e n j) x = x[j]?.getD 0 := by
  induction j generalizing n x with
  | zero => cases x <;> simp [e, dot, zero_dot]
  | succ j ih =>
    cases x with
    | nil => simp [e, List.replicate_succ, dot]
    | cons a xs =>
      simp only [e, List.replicate_succ, List.cons_append, dot, Int.zero_mul, Int.zero_add,
                 List.getElem?_cons_succ]
      have h := ih (n-1) xs
      simpa [e, Nat.sub_sub, Nat.add_comm] using h

def inverse (n : Nat) (enc dec : List Coordinate) : Bool :=
  decide (dec.map (fun r => (lin n r.coefficients enc,
    dot r.coefficients (enc.map Coordinate.offset) + r.offset)) =
    (List.range n).map (fun j => (e n j, (0 : Int))))

theorem dimension (vs : List Variable) (x : Point) (hx : inside vs x) : x.length = vs.length := by
  induction vs generalizing x with
  | nil => cases x <;> simp_all [inside]
  | cons v vs ih =>
    cases x with
    | nil => simp [inside] at hx
    | cons a xs => exact congrArg Nat.succ (ih xs hx.2.2)

theorem roundtrip (vs : List Variable) (enc dec : List Coordinate) (x : Point)
    (ok : inverse vs.length enc dec = true) (hx : inside vs x) :
    image dec (image enc x) = x := by
  have eq := of_decide_eq_true ok
  let f := fun a : Point × Int => dot a.1 x + a.2
  have h := congrArg (List.map f) eq
  simp only [List.map_map, Function.comp_def, f, unit_dot, Int.add_zero] at h
  change dec.map (fun r => dot r.coefficients (image enc x) + r.offset) = x
  simp only [substitution vs.length, Int.add_assoc]
  rw [h, ← dimension vs x hx]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getElem?_eq_getElem hj]

def floor : Point → List Variable → Int
  | a :: as, v :: vs => min (a*v.lo) (a*v.hi) + floor as vs
  | _, _ => 0

def neg (c : Point) := c.map (fun a => -a)

theorem negative (c x : Point) : dot (neg c) x = -dot c x := by
  induction c generalizing x with
  | nil => simp [neg, dot]
  | cons a as ih =>
    cases x <;> simp [neg, dot, Int.neg_mul, show ∀ p, dot (as.map (fun a => -a)) p = -dot as p from ih]
    omega

theorem interval (vs : List Variable) (x c : Point) (hx : inside vs x) :
    floor c vs ≤ dot c x := by
  induction vs generalizing x c with
  | nil => cases x <;> cases c <;> simp_all [inside, floor, dot]
  | cons v vs ih =>
    cases x with
    | nil => simp [inside] at hx
    | cons a xs =>
      cases c with
      | nil => simp [floor, dot]
      | cons b bs =>
        change min (b*v.lo) (b*v.hi) + floor bs vs ≤ b*a + dot bs xs
        apply Int.add_le_add _ (ih xs bs hx.2.2)
        by_cases h : 0 ≤ b
        · exact Int.le_trans (Int.min_le_left _ _) (Int.mul_le_mul_of_nonneg_left hx.1 h)
        · exact Int.le_trans (Int.min_le_right _ _) (Int.mul_le_mul_of_nonpos_left (by omega) hx.2.1)

def enclosed (vs : List Variable) : List Coordinate → List Variable → Bool
  | [], [] => true
  | r :: rs, v :: ws =>
    decide (v.lo ≤ floor r.coefficients vs + r.offset) &&
    decide (r.offset - floor (neg r.coefficients) vs ≤ v.hi) && enclosed vs rs ws
  | _, _ => false

theorem enclosure (vs ws : List Variable) (m : List Coordinate) (x : Point)
    (ok : enclosed vs m ws = true) (hx : inside vs x) : inside ws (image m x) := by
  induction m generalizing ws with
  | nil => cases ws <;> simp_all [enclosed, inside, image]
  | cons r rs ih =>
    cases ws with
    | nil => simp [enclosed] at ok
    | cons w ws =>
      simp only [enclosed, Bool.and_eq_true, decide_eq_true_eq] at ok
      have lo := interval vs x r.coefficients hx
      have hi := interval vs x (neg r.coefficients) hx
      rw [negative] at hi
      exact ⟨by change w.lo ≤ dot r.coefficients x + r.offset; omega,
             by change dot r.coefficients x + r.offset ≤ w.hi; omega, ih ws ok.2⟩

def rewriteRow (p : Plan) (r : Row) : Row :=
  { r with coefficients := lin p.variables.length r.coefficients p.decode
           rhs := r.rhs - dot r.coefficients (p.decode.map Coordinate.offset) }

def rewriteRules (p : Plan) (s : Scenario) : Scenario :=
  { s with rows := (s.rows.filter fun r => decide ((s.name,r.rule) ∉ p.dropped)).map (rewriteRow p) }

def holds (r : Row) (x : Point) : Bool :=
  if r.sense == "ge" then decide (r.rhs ≤ dot r.coefficients x)
  else decide (dot r.coefficients x ≤ r.rhs)

theorem row_iff (p : Plan) (r : Row) (y : Point) :
    holds (rewriteRow p r) y = holds r (image p.decode y) := by
  simp only [holds, rewriteRow, substitution p.variables.length]
  split <;> simp <;> omega

theorem preserve (t q : Task) (p : Plan) (y : Point)
    (rules : q.scenarios = t.scenarios.map (rewriteRules p))
    (ok : safe t (image p.decode y) = true) : safe q y = true := by
  unfold safe at *
  rw [rules, List.all_map]
  apply List.all_eq_true.mpr
  intro s hs
  have h := List.all_eq_true.mp ok s hs
  change ((s.rows.filter _).map (rewriteRow p)).all (fun r => holds r y) = true
  rw [List.all_map]
  apply List.all_eq_true.mpr
  intro r hr
  change holds (rewriteRow p r) y = true
  rw [row_iff]
  exact List.all_eq_true.mp h r (List.mem_filter.mp hr).1

theorem restore (t q : Task) (p : Plan) (y : Point)
    (rules : q.scenarios = t.scenarios.map (rewriteRules p))
    (all : p.dropped = []) (ok : safe q y = true) : safe t (image p.decode y) = true := by
  unfold safe at *
  rw [rules, List.all_map] at ok
  apply List.all_eq_true.mpr
  intro s hs
  have h := List.all_eq_true.mp ok s hs
  change ((s.rows.filter _).map (rewriteRow p)).all (fun r => holds r y) = true at h
  simp only [all, List.not_mem_nil, not_false_eq_true, decide_true,
             List.all_map, Function.comp_def, row_iff] at h
  apply List.all_eq_true.mpr
  exact fun r hr => List.all_eq_true.mp h r (List.mem_filter.mpr ⟨hr, rfl⟩)

def sign (dir : String) : Int := if dir == "maximize" then -1 else 1

theorem orient (dir : String) (z : Int) : oriented dir z = sign dir * z := by
  unfold sign oriented
  split <;> simp

theorem scale_dot (k : Int) (c y : Point) : dot (c.map (k * ·)) y = k * dot c y := by
  induction c generalizing y with
  | nil => simp [dot]
  | cons a as ih => cases y <;> simp [dot, ih, Int.mul_add, Int.mul_assoc]

def prices (t q : Task) (p : Plan) : Bool :=
  decide (q.constant = 0) &&
  decide (p.offset = oriented t.direction (dot t.objective (p.decode.map Coordinate.offset) + t.constant)) &&
  decide (lin p.variables.length t.objective p.decode =
    q.objective.map ((sign t.direction * (p.scale * sign q.direction)) * ·))

theorem cost_eq (t q : Task) (p : Plan) (y : Point) (ok : prices t q p = true) :
    (norm t).cost (image p.decode y) = convert p ((norm q).cost y) := by
  simp only [prices, Bool.and_eq_true, decide_eq_true_eq] at ok
  simp only [norm, cost, convert, substitution p.variables.length, ok.1.1, ok.1.2, ok.2,
             scale_dot, orient, Int.add_zero, Int.mul_add, Int.add_assoc]
  simp only [Int.mul_assoc]
  unfold sign
  split <;> simp

def projects (t q : Task) (p : Plan) : Bool :=
  inverse t.variables.length p.encode p.decode &&
  enclosed t.variables p.encode q.variables &&
  decide (q.scenarios = t.scenarios.map (rewriteRules p)) && prices t q p

theorem forward (t q : Task) (p : Plan) (ok : projects t q p = true) :
    Transform.Relaxes (norm t) (norm q) (rel p) (convert p) := by
  simp only [projects, Bool.and_eq_true, decide_eq_true_eq] at ok
  rintro x ⟨hx, hr⟩
  have inv := roundtrip t.variables p.encode p.decode x ok.1.1.1 hx
  refine ⟨image p.encode x, ⟨enclosure _ _ _ _ ok.1.1.2 hx, ?_⟩, inv, ?_⟩
  · apply preserve t q p _ ok.1.2
    rwa [inv]
  · rw [← cost_eq t q p _ ok.2, inv]
    exact Int.le_refl _

theorem backward (t q : Task) (p : Plan) (ok : projects t q p = true)
    (all : p.dropped = []) (boxes : enclosed q.variables p.decode t.variables = true) :
    Transform.Recovers (norm t) (norm q) (rel p) (convert p) (image p.decode) := by
  simp only [projects, Bool.and_eq_true, decide_eq_true_eq] at ok
  rintro y ⟨hy, hr⟩
  refine ⟨⟨enclosure _ _ _ _ boxes hy, restore t q p y ok.1.2 all hr⟩, rfl, ?_⟩
  rw [cost_eq t q p y ok.2]
  exact Int.le_refl _

/- A lower bound in minimization units, with optional nonnegative row
   multipliers and an exact integer rounding step. -/
def slack (r : Row) : Coordinate :=
  if r.sense == "ge" then ⟨r.coefficients, -r.rhs⟩ else ⟨neg r.coefficients, r.rhs⟩

theorem nonneg (r : Row) (x : Point) (h : holds r x = true) :
    0 ≤ dot (slack r).coefficients x + (slack r).offset := by
  unfold slack holds at *
  split <;> simp_all [negative] <;> omega

def rows (t : Task) := t.scenarios.flatMap Scenario.rows

theorem weighted (t : Task) (x w : Point) (safeX : safe t x = true)
    (pos : w.all (fun b => decide (0 ≤ b)) = true) :
    0 ≤ dot w (image ((rows t).map slack) x) := by
  have each : ∀ r ∈ rows t, holds r x = true := by
    intro r hr
    obtain ⟨s, hs, h⟩ := List.mem_flatMap.mp hr
    exact List.all_eq_true.mp (List.all_eq_true.mp safeX s hs) r h
  generalize rows t = rs at each ⊢
  induction w generalizing rs with
  | nil => simp [dot]
  | cons a as ih =>
    cases rs with
    | nil => simp [dot, image]
    | cons r rs =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at pos
      exact Int.add_nonneg (Int.mul_nonneg pos.1 (nonneg r x (each r (by simp))))
        (ih pos.2 rs (fun u h => each u (List.mem_cons_of_mem r h)))

def residual (t : Task) (d : Int) (w : Point) :=
  let m := (rows t).map slack
  let c := axpy (-1) (lin t.variables.length w m) (t.objective.map ((d * sign t.direction) * ·))
  floor c t.variables + d * oriented t.direction t.constant - dot w (m.map Coordinate.offset)

theorem bound (t : Task) (d z : Int) (w : Point) (hd : 0 < d)
    (pos : w.all (fun b => decide (0 ≤ b)) = true)
    (ok : d * (z - 1) < residual t d w) : Transform.Bound (norm t) z := by
  rintro x ⟨hx, hr⟩
  let m := (rows t).map slack
  have h := weighted t x w hr pos
  rw [substitution t.variables.length] at h
  have lo := interval t.variables x
    (axpy (-1) (lin t.variables.length w m) (t.objective.map ((d * sign t.direction) * ·))) hx
  rw [axpy_dot, scale_dot] at lo
  have costL : residual t d w ≤ d * (norm t).cost x := by
    unfold residual
    simp only [norm, cost, orient, Int.mul_add, Int.mul_assoc, Int.neg_one_mul, m] at lo ⊢
    omega
  have lt := Int.lt_of_lt_of_le ok costL
  apply Int.le_of_not_gt
  intro bad
  exact (Int.not_le.mpr lt) (Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hd))

def IsBound (t : Task) (b : Int) :=
  ∀ x, (problem t).feasible () x → better t b (cost t x) = true

theorem rawBound (t : Task) (b : Int)
    (h : Transform.Bound (norm t) (oriented t.direction b)) : IsBound t b :=
  fun x hx => (preference t _ _).mpr (h x hx)

theorem attain (t : Task) (p : Point) (v : Int) (h : Possible t p ∧ cost t p = v)
    (hb : IsBound t v) : Claim t p v := by
  refine ⟨h.1.1,h.2,h.1.2,?_⟩
  intro x hx
  change better t (cost t p) (cost t x) = true
  rw [h.2]
  exact hb x hx

end ORProof.SymbolicMap
