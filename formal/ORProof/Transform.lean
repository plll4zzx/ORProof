import Std

/- Costs are normalized to minimization. Transfer functions may include a
   unit conversion and an additive error. No solver or attained optimum is assumed. -/
namespace ORProof.Transform

variable {X Y Z : Type}

structure Model (X : Type) where
  feasible : X → Prop
  cost : X → Int

def Bound (p : Model X) (l : Int) := ∀ x, p.feasible x → l ≤ p.cost x

def Monotone (f : Int → Int) := ∀ a b, a ≤ b → f a ≤ f b

def Relaxes (p : Model X) (q : Model Y) (r : X → Y → Prop) (f : Int → Int) :=
  ∀ x, p.feasible x → ∃ y, q.feasible y ∧ r x y ∧ f (q.cost y) ≤ p.cost x

def Recovers (p : Model X) (q : Model Y) (r : X → Y → Prop) (g : Int → Int) (back : Y → X) :=
  ∀ y, q.feasible y → p.feasible (back y) ∧ r (back y) y ∧ p.cost (back y) ≤ g (q.cost y)

def via (q : Model Y) (r : X → Y → Prop) (s : Y → Z → Prop) (x : X) (z : Z) :=
  ∃ y, q.feasible y ∧ r x y ∧ s y z

variable {p : Model X} {q : Model Y} {t : Model Z}
  {r : X → Y → Prop} {s : Y → Z → Prop} {f g : Int → Int}

theorem forwardTrans (a : Relaxes p q r f) (b : Relaxes q t s g) (hf : Monotone f) :
    Relaxes p t (via q r s) (f ∘ g) := by
  intro x hx
  obtain ⟨y, hy, hxy, yx⟩ := a x hx
  obtain ⟨z, hz, hyz, zy⟩ := b y hy
  exact ⟨z, hz, ⟨y, hy, hxy, hyz⟩, Int.le_trans (hf _ _ zy) yx⟩

theorem recoveryTrans {u : Y → X} {v : Z → Y}
    (a : Recovers p q r f u) (b : Recovers q t s g v) (hf : Monotone f) :
    Recovers p t (via q r s) (f ∘ g) (u ∘ v) := by
  intro z hz
  obtain ⟨hy, hyz, yz⟩ := b z hz
  obtain ⟨hx, hxy, xy⟩ := a (v z) hy
  exact ⟨hx, ⟨v z, hy, hxy, hyz⟩, Int.le_trans xy (hf _ _ yz)⟩

theorem liftBound (h : Relaxes p q r f) (hf : Monotone f) {l : Int} (lower : Bound q l) :
    Bound p (f l) := by
  intro x hx
  obtain ⟨y, hy, _, hcost⟩ := h x hx
  exact Int.le_trans (hf _ _ (lower y hy)) hcost

theorem liftEmpty (h : Relaxes p q r f) (empty : ∀ y, ¬q.feasible y) : ∀ x, ¬p.feasible x := by
  intro x hx
  obtain ⟨y, hy, _⟩ := h x hx
  exact empty y hy

theorem close {p : Model X} {x : X} (hx : p.feasible x) (h : Bound p (p.cost x)) :
    p.feasible x ∧ ∀ y, p.feasible y → p.cost x ≤ p.cost y := ⟨hx, h⟩

end ORProof.Transform
