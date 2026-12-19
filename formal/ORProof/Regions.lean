import Std

/- Feasibility is included in each region predicate. Costs have been
   normalized to minimization (negate a maximization objective). -/
namespace ORProof.Regions

variable {X I : Type} {cost : X → Int} {R S : X → Prop} {children : I → X → Prop}
variable {l u v : Int} {p : X}

def Bound (cost : X → Int) (R : X → Prop) (l : Int) : Prop :=
  ∀ x, R x → l ≤ cost x

def Empty (R : X → Prop) : Prop := ∀ x, R x → False

def Covers (R : X → Prop) (children : I → X → Prop) : Prop :=
  ∀ x, R x → ∃ i, children i x

theorem restrict (h : Bound cost R l) (sub : ∀ x, S x → R x) : Bound cost S l :=
  fun x hx => h x (sub x hx)

theorem tighten (a : Bound cost R l) (b : Bound cost R u) : Bound cost R (max l u) := by
  intro x hx
  have hl := a x hx
  have hu := b x hx
  omega

theorem cover (hc : Covers R children)
    (localFacts : ∀ i, Empty (children i) ∨ ∃ b, l ≤ b ∧ Bound cost (children i) b) :
    Bound cost R l := by
  intro x hx
  obtain ⟨i, hi⟩ := hc x hx
  rcases localFacts i with he | ⟨b, hb, h⟩
  · exact (he x hi).elim
  · exact Int.le_trans hb (h x hi)

theorem exhaust (hc : Covers R children) (he : ∀ i, Empty (children i)) : Empty R := by
  intro x hx
  obtain ⟨i, hi⟩ := hc x hx
  exact he i x hi

theorem prune (h : Bound cost R l) (cut : u ≤ l) : ∀ x, R x → ¬cost x < u := by
  intro x hx
  have := h x hx
  omega

theorem close (feasible : R p) (h : Bound cost R (cost p)) :
    R p ∧ ∀ x, R x → cost p ≤ cost x := ⟨feasible, h⟩

/-- To enumerate all ties, every solution no worse than the current witness
    must already have been recorded or still be covered by a live region. -/
def Recorded (cost : X → Int) (R seen : X → Prop) (u : Int) : Prop :=
  ∀ x, R x → cost x ≤ u → seen x

variable {seen : X → Prop}

theorem strictPrune (h : Bound cost R l) (cut : u < l) : Recorded cost R seen u := by
  intro x hx le
  have := h x hx
  omega

theorem improve (h : Recorded cost R seen u) (better : v ≤ u) : Recorded cost R seen v :=
  fun x hx le => h x hx (Int.le_trans le better)

theorem collect (hc : Covers R children) (h : ∀ i, Recorded cost (children i) seen u) :
    Recorded cost R seen u := by
  intro x hx le
  obtain ⟨i, hi⟩ := hc x hx
  exact h i x hi le

theorem allOptima (feasible : R p) (h : Bound cost R (cost p))
    (complete : Recorded cost R seen (cost p)) (valid : ∀ x, seen x → R x) :
    ∀ x, (R x ∧ ∀ y, R y → cost x ≤ cost y) ↔ (seen x ∧ cost x = cost p) := by
  intro x
  constructor
  · rintro ⟨hx, opt⟩
    exact ⟨complete x hx (opt p feasible), Int.le_antisymm (opt p feasible) (h x hx)⟩
  · rintro ⟨hs, eq⟩
    exact ⟨valid x hs, fun y hy => eq ▸ h y hy⟩

theorem average {a b : X → Int} (work : ∀ x, R x → l ≤ a x + b x) :
    Bound (fun x => max (a x) (b x)) R ((l + 1) / 2) := by
  intro x hx
  have := work x hx
  change (l + 1) / 2 ≤ max (a x) (b x)
  omega

end ORProof.Regions
