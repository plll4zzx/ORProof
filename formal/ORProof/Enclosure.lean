import ORProof.QueueSound

/- Certified box arithmetic for the integer-scaled objective and predicates.
   Bounds include endpoints. A possible predicate need not have a witness. -/
namespace ORProof.Enclosure
open Queue

abbrev Span := Int × Int
def Holds (i : Span) (x : Int) : Prop := i.1 ≤ x ∧ x ≤ i.2

private theorem coordinate {b : Box} {xs : List Int} (h : contains b xs = true) (i : Nat) :
    Holds (b[i]?.getD (0,0)) (xs[i]?.getD 0) := by
  induction b generalizing xs i with
  | nil =>
    simp [contains] at h
    have hx := List.length_eq_zero_iff.mp h.symm
    subst xs
    simp [Holds]
  | cons p rest ih =>
    cases xs with
    | nil => simp [contains] at h
    | cons x tail =>
      simp [contains] at h
      cases i with
      | zero => exact h.2.1
      | succ i => exact ih (xs := tail) (by simp [contains,h.1]; exact h.2.2) i

private theorem line {x lo hi : Int} (h : lo ≤ x ∧ x ≤ hi) (y : Int) :
    min (lo*y) (hi*y) ≤ x*y ∧ x*y ≤ max (lo*y) (hi*y) := by
  by_cases pos : 0 ≤ y
  · have a := Int.mul_le_mul_of_nonneg_right h.1 pos
    have b := Int.mul_le_mul_of_nonneg_right h.2 pos
    omega
  · have neg : y ≤ 0 := by omega
    have a := Int.mul_le_mul_of_nonpos_right h.1 neg
    have b := Int.mul_le_mul_of_nonpos_right h.2 neg
    omega

def product (a b : Span) : Span :=
  (min (min (a.1*b.1) (a.1*b.2)) (min (a.2*b.1) (a.2*b.2)),
   max (max (a.1*b.1) (a.1*b.2)) (max (a.2*b.1) (a.2*b.2)))

theorem product_sound {x y : Int} {a b : Span} (ha : Holds a x) (hb : Holds b y) :
    Holds (product a b) (x*y) := by
  have left := line hb a.1
  have right := line hb a.2
  have mid := line ha y
  rw [Int.mul_comm _ a.1, Int.mul_comm _ a.1, Int.mul_comm _ a.1] at left
  rw [Int.mul_comm _ a.2, Int.mul_comm _ a.2, Int.mul_comm _ a.2] at right
  simp only [Holds,product]
  omega

inductive Term where
  | const (n : Int)
  | coord (i : Nat)
  | add (a b : Term) | sub (a b : Term) | mul (a b : Term)
  | least (a b : Term) | greatest (a b : Term)
  | div (a : Term) (d : Nat)  -- floor division by d+1

def eval (xs : List Int) : Term → Int
  | .const n => n
  | .coord i => xs[i]?.getD 0
  | .add a b => eval xs a + eval xs b
  | .sub a b => eval xs a - eval xs b
  | .mul a b => eval xs a * eval xs b
  | .least a b => min (eval xs a) (eval xs b)
  | .greatest a b => max (eval xs a) (eval xs b)
  | .div a d => eval xs a / (↑(d+1) : Int)

def range (box : Box) : Term → Span
  | .const n => (n,n)
  | .coord i => box[i]?.getD (0,0)
  | .add a b => ((range box a).1 + (range box b).1, (range box a).2 + (range box b).2)
  | .sub a b => ((range box a).1 - (range box b).2, (range box a).2 - (range box b).1)
  | .mul a b => product (range box a) (range box b)
  | .least a b => (min (range box a).1 (range box b).1, min (range box a).2 (range box b).2)
  | .greatest a b => (max (range box a).1 (range box b).1, max (range box a).2 (range box b).2)
  | .div a d => ((range box a).1 / (↑(d+1) : Int), (range box a).2 / (↑(d+1) : Int))

theorem range_sound {b : Box} {xs : List Int} (h : contains b xs = true) (t : Term) :
    Holds (range b t) (eval xs t) := by
  induction t with
  | const n => exact ⟨Int.le_refl _,Int.le_refl _⟩
  | coord i => exact coordinate h i
  | mul a b ha hb => exact product_sound ha hb
  | div a d ha =>
    have pos : (0 : Int) < ↑(d+1) := by omega
    exact ⟨Int.ediv_le_ediv pos ha.1, Int.ediv_le_ediv pos ha.2⟩
  | _ => simp only [Holds,range,eval] at *; omega

inductive Test where
  | truth (v : Bool)
  | le (a b : Term) | lt (a b : Term) | eq (a b : Term)
  | both (a b : Test) | either (a b : Test)

def accepts (xs : List Int) : Test → Bool
  | .truth v => v
  | .le a b => decide (eval xs a ≤ eval xs b)
  | .lt a b => decide (eval xs a < eval xs b)
  | .eq a b => decide (eval xs a = eval xs b)
  | .both a b => accepts xs a && accepts xs b
  | .either a b => accepts xs a || accepts xs b

def possible (box : Box) : Test → Bool
  | .truth v => v
  | .le a b => decide ((range box a).1 ≤ (range box b).2)
  | .lt a b => decide ((range box a).1 < (range box b).2)
  | .eq a b => decide ((range box a).1 ≤ (range box b).2 ∧ (range box b).1 ≤ (range box a).2)
  | .both a b => possible box a && possible box b
  | .either a b => possible box a || possible box b

theorem possible_sound {b : Box} {xs : List Int} (h : contains b xs = true) (t : Test) :
    accepts xs t = true → possible b t = true := by
  induction t with
  | truth => exact id
  | both a d ha hd =>
    simp only [accepts,possible,Bool.and_eq_true]
    exact fun h => ⟨ha h.1,hd h.2⟩
  | either a d ha hd =>
    simp only [accepts,possible,Bool.or_eq_true]
    exact fun h => h.imp ha hd
  | le a d | lt a d | eq a d =>
    have left := range_sound h a
    have right := range_sound h d
    simp only [accepts,possible,decide_eq_true_eq,Holds] at *
    omega

structure Model where
  cost : Term
  constraints : Test
  maximize : Bool

def Model.value (m : Model) (xs : List Int) : Int :=
  if m.maximize then -(eval xs m.cost) else eval xs m.cost

def Model.annotate (m : Model) (b : Box) : Region :=
  let p := range b m.cost
  ⟨b, if m.maximize then -p.2 else p.1, !(possible b m.constraints)⟩

theorem Model.sound {m : Model} {b : Box} {xs : List Int}
    (valid : accepts xs m.constraints = true) (inside : contains b xs = true) :
    (m.annotate b).empty = false ∧ (m.annotate b).dual ≤ m.value xs := by
  have ok := possible_sound inside _ valid
  have cost := range_sound inside m.cost
  simp only [Holds] at cost
  cases dir : m.maximize <;> simp [Model.annotate, Model.value, dir, ok] <;> omega

/- A conservative label can be safe even when it does not match the
   interpreter. The separate exact check binds both fields to the model. -/
def Model.covers (m : Model) (r : Region) : Bool :=
  decide (r.dual ≤ (m.annotate r.box).dual) && (!r.empty || (m.annotate r.box).empty)

theorem Model.transfer {X : Type} {valid : X → Prop} {objective : X → Int}
    {coords : X → List Int} {m : Model} {r : Region}
    (agrees : ∀ x, objective x = m.value (coords x))
    (admits : ∀ x, valid x → accepts (coords x) m.constraints = true)
    (label : m.covers r = true) (x : X) (hx : valid x)
    (inside : contains r.box (coords x) = true) : r.empty = false ∧ r.dual ≤ objective x := by
  obtain ⟨notEmpty,price⟩ := Model.sound (m := m) (admits x hx) inside
  simp [covers,notEmpty] at label
  rw [agrees x]
  exact ⟨label.2, Int.le_trans label.1 price⟩


end ORProof.Enclosure
