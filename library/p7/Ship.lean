/- The original model has integer shipments and binary openings. Construct
   the customer-major network and a feasible flow for each feasible decision. -/
namespace Ship
open Flow

abbrev Fn := Nat → Int
abbrev Matrix := Nat → Fn

def sum : List Nat → Fn → Int
  | [], _ => 0
  | i :: is, f => f i + sum is f

theorem add (is : List Nat) (f g : Fn) :
    sum is (fun i => f i + g i) = sum is f + sum is g := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [sum, ih]; omega

theorem sub (is : List Nat) (f g : Fn) :
    sum is (fun i => f i - g i) = sum is f - sum is g := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [sum, ih]; omega

theorem mul (is : List Nat) (f : Fn) (k : Int) :
    sum is (fun i => f i * k) = sum is f * k := by
  induction is with
  | nil => simp [sum]
  | cons i is ih => simp only [sum, ih, Int.add_mul]

theorem swap (is js : List Nat) (f : Matrix) :
    sum js (fun j => sum is (f j)) = sum is (fun i => sum js (fun j => f j i)) := by
  induction js with
  | nil =>
    induction is with
    | nil => rfl
    | cons i is ih => simp only [sum] at *; omega
  | cons j js ih =>
    simp only [sum, ih, add]

theorem congr (is : List Nat) (f g : Fn) (h : ∀ i ∈ is, f i = g i) :
    sum is f = sum is g := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [sum, h i (by simp), ih (fun j hj => h j (by simp [hj]))]

theorem mono (is : List Nat) (f g : Fn) (h : ∀ i ∈ is, f i ≤ g i) :
    sum is f ≤ sum is g := by
  induction is with
  | nil => exact Int.le_refl _
  | cons i is ih => exact Int.add_le_add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem nonneg (is : List Nat) (f : Fn) (h : ∀ i ∈ is, 0 ≤ f i) :
    0 ≤ sum is f := by
  induction is with
  | nil => exact Int.le_refl _
  | cons i is ih => exact Int.add_nonneg (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem component (is : List Nat) (f : Fn) (h : ∀ i ∈ is, 0 ≤ f i) (k : Nat) (hk : k ∈ is) :
    f k ≤ sum is f := by
  induction is with
  | nil => contradiction
  | cons i is ih =>
    have tail : ∀ j ∈ is, 0 ≤ f j := fun j hj => h j (by simp [hj])
    have := h i (by simp)
    have := nonneg _ _ tail
    simp only [sum]
    rcases List.mem_cons.mp hk with eq | In
    · subst k; omega
    · have := ih tail In; omega

theorem append_total (w : Arc → Int) (a b : List Arc) (x y : Vec)
    (len : a.length = x.length) :
    total w (a ++ b) (x ++ y) = total w a x + total w b y := by
  induction a generalizing x with
  | nil => cases x <;> simp_all [total]
  | cons u us ih =>
    cases x with
    | nil => simp at len
    | cons v vs =>
      simp at len
      simp only [List.cons_append, total, ih _ len]
      omega

theorem row (w : Arc → Int) (is : List Nat) (a : Nat → Arc) (x : Fn) :
    total w (is.map a) (is.map x) = sum is (fun i => x i * w (a i)) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [sum, total, ih]

def rows {α : Type} (js is : List Nat) (f : Nat → Nat → α) :=
  js.flatMap fun j => is.map (f j)

theorem matrix (w : Arc → Int) (js is : List Nat) (a : Nat → Nat → Arc) (x : Matrix) :
    total w (rows js is a) (rows js is x) =
      sum js (fun j => sum is (fun i => x j i * w (a j i))) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change total w (is.map (a j) ++ rows js is a) (is.map (x j) ++ rows js is x) = _
    rw [append_total _ _ _ _ _ (by simp), row, ih]
    rfl

theorem prepend (is : List Nat) (a : Nat → Arc) (x : Fn) (rest : List Arc) (ys : Vec)
    (h : ∀ i ∈ is, (a i).lo ≤ x i ∧ x i ≤ (a i).hi)
    (ok : boxed rest ys = true) : boxed (is.map a ++ rest) (is.map x ++ ys) = true := by
  induction is with
  | nil => exact ok
  | cons i is ih =>
    simp only [List.map_cons, List.cons_append, boxed, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h i (by simp), ih (fun j hj => h j (by simp [hj]))⟩

theorem matrix_box (js is : List Nat) (a : Nat → Nat → Arc) (x : Matrix)
    (h : ∀ j ∈ js, ∀ i ∈ is, (a j i).lo ≤ x j i ∧ x j i ≤ (a j i).hi) :
    boxed (rows js is a) (rows js is x) = true := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    exact prepend is _ _ (rows js is a) (rows js is x) (h j (by simp))
      (ih (fun k hk => h k (by simp [hk])))

theorem zero_of_dot (s : Vec) (h : ∀ p, dot s p = 0) :
    s.all (fun x => x == 0) = true := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    have shift (p : Price) : dot xs p = 0 := by
      have hp := h (fun i => Nat.casesOn i 0 p)
      change x * 0 + dot xs p = 0 at hp
      simpa using hp
    have hx := h (fun _ => 1)
    simp only [dot, shift, Int.mul_one, Int.add_zero] at hx
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq]
    exact ⟨hx, ih shift⟩

theorem dot_list (n : Nat) (f : Fn) (p : Price) :
    dot ((List.range n).map f) p = sum (List.range n) (fun i => f i * p i) := by
  have shift (is : List Nat) (g : Fn) :
      sum (is.map Nat.succ) g = sum is (fun i => g (i+1)) := by
    induction is with
    | nil => rfl
    | cons i is ih => simp [sum, ih]
  induction n generalizing f p with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, dot, sum, shift, ih]
    rfl

theorem dot_pad (n : Nat) (s : Vec) (p : Price) :
    dot (List.replicate n 0 ++ s) p = dot s (fun i => p (n+i)) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, dot, Int.zero_mul, Int.zero_add, ih]
    simp [Nat.succ_add]

structure Model where
  m : Nat
  n : Nat
  cap : Fn
  fixed : Fn
  rate : Fn
  mode : Nat → Option Bool
  demand : Fn
  cost : Matrix
  factor : Int

namespace Model

def sites (w : Model) := List.range w.m
def clients (w : Model) := List.range w.n
def load (w : Model) (x : Matrix) (i : Nat) := sum w.clients (fun j => x j i)
def source (w : Model) (i : Nat) : Arc :=
  ⟨0, i+1, 0, if w.mode i = some false then 0 else w.cap i,
    if w.mode i = none then w.rate i else 0⟩
def delivery (w : Model) (j i : Nat) : Arc :=
  ⟨i+1, w.m+j+1, 0, w.demand j, w.cost j i⟩
def edges (w : Model) :=
  w.sites.map w.source ++ rows w.clients w.sites w.delivery
def project (w : Model) (x : Matrix) :=
  w.sites.map (w.load x) ++ rows w.clients w.sites x
def supply (w : Model) :=
  sum w.clients w.demand :: (List.replicate w.m 0 ++ w.clients.map (fun j => -w.demand j))

def valid (w : Model) : Prop :=
  0 < w.factor ∧ ∀ i ∈ w.sites, 0 < w.cap i ∧ 0 ≤ w.fixed i ∧
    (w.mode i = none → 0 ≤ w.rate i ∧ w.fixed i = w.factor * (w.cap i * w.rate i))

def allowed (w : Model) (y : Nat → Bool) (x : Matrix) : Prop :=
  (∀ i ∈ w.sites, (w.mode i = none ∨ w.mode i = some (y i)) ∧
    w.load x i ≤ (if y i then w.cap i else 0)) ∧
  (∀ j ∈ w.clients, (∀ i ∈ w.sites, 0 ≤ x j i) ∧ sum w.sites (x j) = w.demand j)

variable (w : Model) (y : Nat → Bool) (x : Matrix)

theorem arc_bounds (v : w.valid) (h : w.allowed y x) :
    boxed w.edges (w.project x) = true := by
  apply prepend w.sites w.source (w.load x)
  · intro i hi
    obtain ⟨mode, cap⟩ := h.1 i hi
    have pos := (v.2 i hi).1
    refine ⟨nonneg _ _ (fun j hj => (h.2 j hj).1 i hi), ?_⟩
    change w.load x i ≤ if w.mode i = some false then 0 else w.cap i
    cases hy : y i <;> simp [hy] at mode cap
    · split <;> omega
    · split <;> simp_all
  · apply matrix_box
    intro j hj i hi
    obtain ⟨nn, rowSum⟩ := h.2 j hj
    refine ⟨nn i hi, ?_⟩
    change x j i ≤ w.demand j
    rw [← rowSum]
    exact component _ _ nn i hi

theorem costs (f : Arc → Int) :
    total f w.edges (w.project x) =
      sum w.sites (fun i => w.load x i * f (w.source i)) +
      sum w.clients (fun j => sum w.sites (fun i => x j i * f (w.delivery j i))) := by
  unfold edges project
  rw [append_total _ _ _ _ _ (by simp), row, matrix]

theorem shipping_balance (p : Price) (h : w.allowed y x) :
    sum w.clients (fun j => sum w.sites (fun i => x j i * (w.delivery j i).diff p)) =
      sum w.sites (fun i => w.load x i * p (i+1)) -
      sum w.clients (fun j => w.demand j * p (w.m+j+1)) := by
  have rowSum (j : Nat) (hj : j ∈ w.clients) :
      sum w.sites (fun i => x j i * (w.delivery j i).diff p) =
      sum w.sites (fun i => x j i * p (i+1)) - w.demand j * p (w.m+j+1) := by
    simp only [delivery, Arc.diff, Int.mul_sub]
    rw [sub, mul, (h.2 j hj).2]
  rw [congr w.clients _ _ rowSum, sub, swap w.sites w.clients (fun j i => x j i * p (i+1))]
  simp only [load, mul]

theorem total_load (h : w.allowed y x) :
    sum w.sites (w.load x) = sum w.clients w.demand := by
  rw [← congr w.clients (fun j => sum w.sites (x j)) w.demand (fun j hj => (h.2 j hj).2)]
  exact (swap w.sites w.clients x).symm

theorem supply_dot (p : Price) :
    dot w.supply p = sum w.clients w.demand * p 0 -
      sum w.clients (fun j => w.demand j * p (w.m+j+1)) := by
  unfold supply
  rw [dot, dot_pad, clients, dot_list]
  have neg (js : List Nat) :
      sum js (fun j => -w.demand j * p (w.m+j+1)) =
      -sum js (fun j => w.demand j * p (w.m+j+1)) := by
    induction js with
    | nil => rfl
    | cons j js ih => simp only [sum, Int.neg_mul, ih] at *; omega
  rw [neg]
  omega

theorem projection (v : w.valid) (h : w.allowed y x) :
    feasible w.edges w.supply (w.project x) = true := by
  refine Bool.and_eq_true_iff.mpr ⟨w.arc_bounds y x v h, zero_of_dot _ ?_⟩
  intro p
  have eq := balance w.edges w.supply (w.project x) p
  rw [w.costs, w.shipping_balance y x p h, w.supply_dot] at eq
  have out :
      sum w.sites (fun i => w.load x i * (w.source i).diff p) =
      sum w.clients w.demand * p 0 - sum w.sites (fun i => w.load x i * p (i+1)) := by
    simp only [source, Arc.diff, Int.mul_sub]
    rw [sub, mul, w.total_load y x h]
  rw [out] at eq
  omega

def opening (w : Model) (y : Nat → Bool) (i : Nat) :=
  if y i then w.fixed i else 0
def committed (w : Model) (i : Nat) :=
  if w.mode i = some true then w.fixed i else 0
def offset (w : Model) := sum w.sites w.committed
def objective (w : Model) (y : Nat → Bool) (x : Matrix) :=
  sum w.sites (w.opening y) +
    sum w.clients (fun j => sum w.sites (fun i => x j i * w.cost j i)) * w.factor

theorem compare_site (v : w.valid) (h : w.allowed y x) (i : Nat) (hi : i ∈ w.sites) :
    w.committed i + (w.load x i * (w.source i).cost) * w.factor ≤ w.opening y i := by
  obtain ⟨mode, cap⟩ := h.1 i hi
  rcases mode with free | assigned
  · obtain ⟨rate, fixed⟩ := (v.2 i hi).2.2 free
    simp only [committed, opening, source, free, reduceCtorEq, if_false, if_true, Int.zero_add]
    rw [Int.mul_comm _ w.factor]
    have le := Int.mul_le_mul_of_nonneg_left
      (Int.mul_le_mul_of_nonneg_right cap rate) (Int.le_of_lt v.1)
    cases hy : y i <;> simp [hy] at le ⊢ <;> omega
  · cases hy : y i <;> simp [hy] at assigned <;>
      simp [committed, opening, source, assigned, hy]

theorem relaxation (v : w.valid) (h : w.allowed y x) :
    w.offset + w.factor * total Arc.cost w.edges (w.project x) ≤ w.objective y x := by
  rw [w.costs, Int.mul_comm w.factor, Int.add_mul]
  have le := mono _ _ _ (w.compare_site y x v h)
  rw [add, mul] at le
  unfold offset objective
  simp only [delivery] at *
  omega

theorem lower (v : w.valid) (bound : Int)
    (e : RegionLower w.edges w.supply w.factor w.offset bound) :
    ∀ openings shipments, w.allowed openings shipments →
      bound ≤ w.objective openings shipments := by
  intro a z h
  exact Int.le_trans (e.2 _ (w.projection a z v h)) (w.relaxation a z v h)

theorem excluded (v : w.valid) (e : ∀ f, feasible w.edges w.supply f ≠ true) :
    ∀ openings shipments, ¬w.allowed openings shipments := by
  intro a z h
  exact e _ (w.projection a z v h)

def validB (w : Model) : Bool :=
  decide (0 < w.factor) && w.sites.all fun i =>
    decide (0 < w.cap i ∧ 0 ≤ w.fixed i ∧
      (w.mode i = none → 0 ≤ w.rate i ∧ w.fixed i = w.factor * (w.cap i * w.rate i)))

def allowedB (w : Model) (y : Nat → Bool) (x : Matrix) : Bool :=
  (w.sites.all fun i =>
    decide ((w.mode i = none ∨ w.mode i = some (y i)) ∧
      w.load x i ≤ (if y i then w.cap i else 0))) &&
  (w.clients.all fun j =>
    (w.sites.all fun i => decide (0 ≤ x j i)) && decide (sum w.sites (x j) = w.demand j))

theorem validB_sound (h : w.validB = true) : w.valid := by
  simpa only [validB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, valid] using h

theorem allowedB_sound (h : w.allowedB y x = true) : w.allowed y x := by
  simpa only [allowedB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, allowed] using h

def branch (w : Model) (i : Nat) (b : Bool) : Model :=
  {w with mode := fun k => if k = i then some b else w.mode k}

theorem inherit_branch (i : Nat) (b : Bool) (h : w.allowed y x) (pick : y i = b) :
    (w.branch i b).allowed y x := by
  refine ⟨?_, h.2⟩
  intro k hk
  obtain ⟨mode, cap⟩ := h.1 k hk
  refine ⟨?_, cap⟩
  by_cases hit : k = i
  · right; simp [branch, hit, pick]
  · simpa only [branch, if_neg hit] using mode

def Lower (w : Model) (b : Int) : Prop :=
  ∀ a z, w.allowed a z → b ≤ w.objective a z

theorem binary (i : Nat) (b : Int) (l : (w.branch i false).Lower b)
    (r : (w.branch i true).Lower b) : w.Lower b := by
  intro a z h
  cases pick : a i with
  | false => exact l a z (w.inherit_branch _ _ _ _ h pick)
  | true => exact r a z (w.inherit_branch _ _ _ _ h pick)

theorem weaken (l b : Int) (h : w.Lower l) (le : b ≤ l) : w.Lower b :=
  fun a z ok => Int.le_trans le (h a z ok)

theorem from_flow (xs : Vec) (p : Price) (v b : Int)
    (validData : w.validB = true)
    (ok : feasible w.edges w.supply xs = true)
    (rc : residual p w.edges xs = true)
    (value : total Arc.cost w.edges xs = v)
    (eq : b = w.offset + w.factor * v) : w.Lower b := by
  have validW := w.validB_sound validData
  have best := Flow.optimal _ _ _ _ _ ok rc value
  exact w.lower validW b (Flow.lift _ _ _ _ _ _ _ best validW.1 eq)

theorem from_cut (p : Price) (b : Int) (validData : w.validB = true)
    (cut : capacity p w.edges < dot w.supply p) : w.Lower b :=
  fun a z ok => False.elim (w.excluded (w.validB_sound validData) (Flow.cut _ _ _ cut) a z ok)

def Answer (w : Model) (y : Nat → Bool) (x : Matrix) (l u : Int) : Prop :=
  w.allowed y x ∧ w.objective y x = u ∧ w.Lower l

theorem answer (l u : Int) (h : w.Lower l)
    (ok : w.allowedB y x = true) (eq : w.objective y x = u) : w.Answer y x l u :=
  ⟨w.allowedB_sound _ _ ok, eq, h⟩

theorem best (v : Int) (h : w.Answer y x v v) :
    w.allowed y x ∧ ∀ a z, w.allowed a z → w.objective y x ≤ w.objective a z := by
  rw [h.2.1]
  exact ⟨h.1,h.2.2⟩

theorem twice (l u : Int) (h : w.Answer y x l u) (le : u ≤ 2*l) :
    w.allowed y x ∧ ∀ a z, w.allowed a z → w.objective y x ≤ 2*w.objective a z := by
  refine ⟨h.1, ?_⟩
  intro a z ok
  have := h.2.2 _ _ ok
  rw [h.2.1]
  omega

end Model

end Ship
