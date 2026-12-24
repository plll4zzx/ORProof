namespace ORProof.Feedback
open Semantics Separation

def gap (x : Point) (r : Row) : Nat :=
  let lhs := dot r.coefficients x
  (if r.sense == "ge" then r.rhs - lhs else lhs - r.rhs).toNat

def hits (x : Point) (rs : List Row) := (rs.filter (fun r => 0 < gap x r)).length
def mass (x : Point) (rs : List Row) := (rs.map (gap x)).sum

theorem summary (x : Point) (s : Scenario) :
    hits x s.rows ≤ mass x s.rows ∧
    (hits x s.rows = 0 → mass x s.rows = 0) ∧
    (hits x s.rows = 0 ↔ accepts s x = true) := by
  unfold accepts
  induction s.rows with
  | nil => simp [hits, mass]
  | cons r rs ih =>
    have zero : gap x r = 0 ↔
        (if r.sense == "ge" then decide (r.rhs ≤ dot r.coefficients x)
         else decide (dot r.coefficients x ≤ r.rhs)) = true := by
      unfold gap
      dsimp
      split <;> simp <;> omega
    simp only [hits, mass, List.map_cons, List.sum_cons, List.filter_cons,
      List.all_cons, Bool.and_eq_true, ← zero] at *
    split <;> simp_all <;> omega

abbrev Score := Nat → Nat → Nat
def Faithful (f : Score) := ∀ h g, h ≤ g → (h = 0 → g = 0) → (f h g = 0 ↔ h = 0)

def weight (f : Score) (r : Answer) (s : Scenario) :=
  match r with
  | none => 0
  | some (x,_) => f (hits x s.rows) (mass x s.rows)

def select (w : Scenario → Nat) : Active → Option Scenario
  | [] => none
  | s :: ss =>
    match select w ss with
    | none => if w s = 0 then none else some s
    | some t => if w t ≤ w s then some s else some t

theorem chosen (w : Scenario → Nat) (ss : Active) :
    match select w ss with
    | none => ∀ s ∈ ss, w s = 0
    | some s => s ∈ ss ∧ 0 < w s := by
  induction ss with
  | nil => simp [select]
  | cons s ss ih =>
    rw [select]
    cases h : select w ss with
    | none =>
      rw [h] at ih
      by_cases z : w s = 0 <;> simp_all <;> omega
    | some t =>
      rw [h] at ih
      change t ∈ ss ∧ 0 < w t at ih
      by_cases z : w t ≤ w s
      · simp [z]; omega
      · simp [z, ih]

def picked (t : Task) (solve : Active → Answer) (f : Score) (a : Active) :=
  select (weight f (solve a)) t.scenarios

def policy (t : Task) (solve : Active → Answer) (f : Score) :=
  { machine t solve with allowed := fun a s => picked t solve f a = some s }

theorem bounded (t : Task) (solve : Active → Answer) (f : Score)
    (faith : Faithful f) (v : valid t = true)
    (oracle : ∀ a, Admissible t a → Requested (restrict t a) (solve a))
    (a : Active) (init : Admissible t a) :
    Loop.Within (policy t solve f) (Requested t) (missing a t.scenarios + 1) a := by
  have z : ∀ r s, weight f r s = 0 ↔ passes s r = true := by
    rintro (_ | ⟨x,c⟩) s
    · simp [weight, passes]
    · obtain ⟨h,g,e⟩ := summary x s
      exact (faith _ _ h g).trans e
  have cut : ∀ b s, Admissible t b → picked t solve f b = some s → Cut t b (solve b) s := by
    intro b s hb hs
    have h := chosen (weight f (solve b)) t.scenarios
    unfold picked at hs
    rw [hs] at h
    change s ∈ t.scenarios ∧ 0 < weight f (solve b) s at h
    have fail := mt (z (solve b) s).mpr (Nat.ne_of_gt h.2)
    exact ⟨h.1, fun mem => fail (passes_active t b _ (oracle b hb) s mem), Bool.eq_false_iff.mpr fail⟩
  have old := obligations t solve v oracle
  apply Loop.sound (policy t solve f) (Requested t) (inv := Admissible t)
    (rank := fun b => missing b t.scenarios) _ a init
  constructor
  · exact old.safe
  · intro b hb guard
    cases hp : picked t solve f b with
    | some s => exact ⟨s,hp⟩
    | none =>
      have h := chosen (weight f (solve b)) t.scenarios
      unfold picked at hp
      rw [hp] at h
      exact False.elim (guard (List.all_eq_true.mpr fun s mem => (z _ s).mp (h s mem)))
  · exact fun b s hb g hs => old.preserve b s hb g (cut b s hb hs)
  · exact fun b s hb g hs => old.decrease b s hb g (cut b s hb hs)
  · exact old.exit

/-- Start even when the empty restriction would violate valid's nonempty requirement. -/
theorem launch (t : Task) (solve : Active → Answer) (f : Score)
    (faith : Faithful f) (v : valid t = true)
    (oracle : ∀ a, Admissible t a → Requested (restrict t a) (solve a))
    (p : Point) (boxPoint : inside t.variables p) :
    match select (weight f (some (p, cost t p))) t.scenarios with
    | none => Possible t p
    | some s => Cut t [] (some (p, cost t p)) s ∧
      Loop.Within (policy t solve f) (Requested t) (missing [s] t.scenarios + 1) [s] := by
  let w := weight f (some (p, cost t p))
  have z : ∀ s, w s = 0 ↔ accepts s p = true := by
    intro s
    obtain ⟨h,g,e⟩ := summary p s
    exact (faith _ _ h g).trans e
  have sel := chosen w t.scenarios
  cases hs : select w t.scenarios with
  | none =>
    rw [hs] at sel
    exact ⟨v, boxPoint, List.all_eq_true.mpr fun s mem => (z s).mp (sel s mem)⟩
  | some s =>
    rw [hs] at sel
    change s ∈ t.scenarios ∧ 0 < w s at sel
    have failed := mt (z s).mpr (Nat.ne_of_gt sel.2)
    exact ⟨⟨sel.1, by simp, Bool.eq_false_iff.mpr failed⟩,
      bounded t solve f faith v oracle [s] ⟨by simp, by simp, by intro x hx; simp at hx; exact hx ▸ sel.1⟩⟩

end ORProof.Feedback
