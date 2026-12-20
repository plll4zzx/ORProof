import ORProof.Semantics

/- Finite affine substitutions. All inequalities used for transfer live in
   minimization units. The final claim uses the original task's preference. -/
namespace ORProof.FixedMap
open Semantics Lean

structure Coordinate where
  coefficients : List Int
  offset : Int
  deriving FromJson, ToExpr

structure Plan where
  schema : String
  variables : List Variable
  encode : List Coordinate
  decode : List Coordinate
  dropped : List (String × String)
  direction : String
  unit : String
  scale : Int
  offset : Int
  deriving FromJson, ToExpr

elab "readPlan " raw:str : term => do
  match Json.parse raw.getString >>= (fromJson? (α := Plan)) with
  | .ok p => return toExpr p
  | .error e => throwError "invalid map: {e}"

def image (m : List Coordinate) (x : Point) :=
  m.map fun a => dot a.coefficients x + a.offset

def oriented (dir : String) (v : Int) := if dir == "maximize" then -v else v

def norm (t : Task) : Transform.Model Point :=
  ⟨(problem t).feasible (), fun x => oriented t.direction (cost t x)⟩

def convert (p : Plan) (v : Int) := p.scale * v + p.offset

def pull (p : Plan) (c : List Int) :=
  (List.range p.variables.length).map fun j =>
    dot c (p.decode.map fun a => a.coefficients[j]?.getD 0)

def transformed (p : Plan) (s : Scenario) : Option Scenario :=
  let rows := s.rows.filterMap fun r =>
    if (s.name,r.rule) ∈ p.dropped then none
    else some { r with
      coefficients := pull p r.coefficients
      rhs := r.rhs - dot r.coefficients (p.decode.map Coordinate.offset) }
  if rows.isEmpty then none else some { s with rows := rows }

/-- Derive the target directly from the host, including the declared omissions. -/
def rebuild (t : Task) (p : Plan) : Task :=
  { t with
    variables := p.variables, unit := p.unit, direction := p.direction
    scenarios := t.scenarios.filterMap (transformed p), constant := 0
    objective := (pull p t.objective).map fun v =>
      oriented p.direction (oriented t.direction v) / p.scale }

def wellFormed (t : Task) (p : Plan) : Bool :=
  let keys := t.scenarios.flatMap fun s => s.rows.map fun r => (s.name,r.rule)
  p.schema == "orproof.fixed-map.v1" && decide (0 < p.scale) &&
  p.encode.length == p.variables.length && p.decode.length == t.variables.length &&
  (p.encode.all fun a => a.coefficients.length == t.variables.length) &&
  (p.decode.all fun a => a.coefficients.length == p.variables.length) &&
  decide p.dropped.Nodup && (p.dropped.all fun k => decide (k ∈ keys)) &&
  p.offset == oriented t.direction (dot t.objective (p.decode.map Coordinate.offset) + t.constant) &&
  (pull p t.objective).all fun v => v % p.scale == 0

def inBox : List Variable → Point → Bool
  | [], [] => true
  | v :: vs, x :: xs => decide (v.lo ≤ x) && decide (x ≤ v.hi) && inBox vs xs
  | _, _ => false

theorem inside_iff (vs : List Variable) (x : Point) : inBox vs x = true ↔ inside vs x := by
  induction vs generalizing x with
  | nil => cases x <;> simp [inBox, inside]
  | cons v vs ih => cases x <;> simp [inBox, inside, ih, and_assoc]

def rel (p : Plan) (x y : Point) := image p.decode y = x

def forwardOK (t q : Task) (p : Plan) :=
  (box t.variables).all fun x =>
    let y := image p.encode x
    decide (image p.decode y = x) && decide (convert p ((norm q).cost y) = (norm t).cost x) &&
      (!safe t x || (inBox q.variables y && safe q y))

def backOK (t q : Task) (p : Plan) :=
  p.dropped.isEmpty && (box q.variables).all fun y =>
    let x := image p.decode y
    decide ((norm t).cost x = convert p ((norm q).cost y)) &&
      (!safe q y || (inBox t.variables x && safe t x))

theorem projection (t q : Task) (p : Plan) (ok : forwardOK t q p = true) :
    Transform.Relaxes (norm t) (norm q) (rel p) (convert p) := by
  rintro x ⟨mem, feasible⟩
  have h := List.all_eq_true.mp ok x ((coverage _ _).mpr mem)
  simp only [Bool.and_eq_true, decide_eq_true_eq, feasible, Bool.not_true, Bool.false_or] at h
  exact ⟨image p.encode x, ⟨(inside_iff _ _).mp h.2.1, h.2.2⟩, h.1.1, by rw [h.1.2]; exact Int.le_refl _⟩

theorem recovery (t q : Task) (p : Plan) (ok : backOK t q p = true) :
    Transform.Recovers (norm t) (norm q) (rel p) (convert p) (image p.decode) := by
  rintro y ⟨mem, feasible⟩
  rw [backOK, Bool.and_eq_true] at ok
  have h := List.all_eq_true.mp ok.2 y ((coverage _ _).mpr mem)
  simp only [Bool.and_eq_true, decide_eq_true_eq, feasible, Bool.not_true, Bool.false_or] at h
  exact ⟨⟨(inside_iff _ _).mp h.2.1, h.2.2⟩, rfl, by rw [h.1]; exact Int.le_refl _⟩

theorem monotone (p : Plan) (pos : 0 < p.scale) : Transform.Monotone (convert p) := by
  intro a b ab
  exact Int.add_le_add_right (Int.mul_le_mul_of_nonneg_left ab (Int.le_of_lt pos)) _

theorem preference (t : Task) (a b : Int) :
    better t a b = true ↔ oriented t.direction a ≤ oriented t.direction b := by
  unfold better oriented
  split <;> simp <;> omega

theorem lift (t q : Task) (p : Plan) (pos : 0 < p.scale)
    (fw : Transform.Relaxes (norm t) (norm q) (rel p) (convert p))
    (y : Point) (v : Int) (h : Claim q y v) :
    Transform.Bound (norm t) (convert p (oriented q.direction v)) := by
  apply Transform.liftBound fw (monotone p pos)
  intro z hz
  rw [← h.2.1]
  exact (preference q _ _).mp (h.2.2.2 z hz)

theorem conclude (t q : Task) (p : Plan) (validHost : valid t = true)
    (back : Transform.Recovers (norm t) (norm q) (rel p) (convert p) (image p.decode))
    (y : Point) (v : Int) (h : Claim q y v)
    (lb : Transform.Bound (norm t) (convert p (oriented q.direction v))) :
    Claim t (image p.decode y) (cost t (image p.decode y)) := by
  obtain ⟨feasible, _, upper⟩ := back y h.2.2.1
  refine ⟨validHost, rfl, feasible, ?_⟩
  intro x hx
  apply (preference t _ _).mpr
  rw [← h.2.1] at lb
  exact Int.le_trans upper (lb x hx)

theorem infeasible (t q : Task) (p : Plan) (validHost : valid t = true)
    (fw : Transform.Relaxes (norm t) (norm q) (rel p) (convert p))
    (h : Impossible q) : Impossible t :=
  ⟨validHost, Transform.liftEmpty fw h.2⟩

end ORProof.FixedMap
