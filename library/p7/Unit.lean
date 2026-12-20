/- A facility of capacity at least the number of cities does not restrict
   assignments of unit demands. The proof works for integer decisions. -/
namespace UnitLocation
open Ship

abbrev Open := Nat → Bool
abbrev Pick := Nat → Nat

def shape (w : Model) : Prop :=
  (∀ i ∈ w.sites, w.mode i = none ∧ (w.n : Int) ≤ w.cap i) ∧
  (∀ j ∈ w.clients, w.demand j = 1)

def legal (w : Model) (y : Open) (a : Pick) : Prop :=
  ∀ j ∈ w.clients, a j ∈ w.sites ∧ y (a j) = true

def shipments (a : Pick) : Matrix :=
  fun j i => if i = a j then 1 else 0

def value (w : Model) (y : Open) (a : Pick) :=
  sum w.sites (w.opening y) + sum w.clients (fun j => w.cost j (a j)) * w.factor

theorem select (is : List Nat) (u : Nat) (f : Fn) (h : is.Nodup) :
    sum is (fun i => (if i = u then 1 else 0) * f i) =
    if u ∈ is then f u else 0 := by
  induction is with
  | nil => simp [sum]
  | cons i is ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp h
    rw [sum,ih rest]
    by_cases hit : i = u
    · subst i; simp [fresh]
    · simp [hit, Ne.symm hit]

theorem count (is : List Nat) (b : Int) :
    sum is (fun _ => b) = (is.length : Int) * b := by
  induction is with
  | nil => simp [sum]
  | cons i is ih => simp [sum,ih,Int.add_mul]; omega

theorem forward (w : Model) (y : Open) (a : Pick) (s : shape w) (h : legal w y a) :
    w.allowed y (shipments a) ∧ w.objective y (shipments a) = value w y a := by
  have unique : w.sites.Nodup := List.nodup_range
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    refine ⟨Or.inl (s.1 i hi).1, ?_⟩
    have le : w.load (shipments a) i ≤ sum w.clients (fun _ => if y i then 1 else 0) := by
      apply mono
      intro j hj
      by_cases e : i = a j
      · simp [shipments,e,(h j hj).2]
      · simp [shipments,e]; split <;> omega
    rw [count] at le
    have len : w.clients.length = w.n := List.length_range
    rw [len] at le
    have := (s.1 i hi).2
    cases hy : y i <;> simp [hy] at le ⊢ <;> omega
  · intro j hj
    refine ⟨fun i _ => ?_, ?_⟩
    · unfold shipments; split <;> omega
    · have := select w.sites (a j) (fun _ => 1) unique
      simpa [shipments,(s.2 j hj),(h j hj).1] using this
  · unfold Model.objective value
    have row : ∀ j ∈ w.clients,
        sum w.sites (fun i => shipments a j i * w.cost j i) = w.cost j (a j) := by
      intro j hj
      simpa [shipments,(h j hj).1] using select w.sites (a j) (w.cost j) unique
    rw [Ship.congr _ _ _ row]

theorem one (is : List Nat) (f : Fn) (nn : ∀ i ∈ is, 0 ≤ f i) (total : sum is f = 1) :
    ∃ u ∈ is, ∀ i ∈ is, f i = if i = u then 1 else 0 := by
  induction is with
  | nil => simp [sum] at total
  | cons i is ih =>
    have tail : ∀ j ∈ is, 0 ≤ f j := fun j hj => nn j (by simp [hj])
    have := nonneg is f tail
    have := nn i (by simp)
    rw [sum] at total
    by_cases zero : f i = 0
    · obtain ⟨u,mem,eq⟩ := ih tail (by omega)
      have ne : i ≠ u := by
        intro same
        subst u
        have := eq i mem
        simp [zero] at this
      refine ⟨u,by simp [mem],?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with e | t
      · subst j; simp [zero,ne]
      · exact eq j t
    · refine ⟨i,by simp,?_⟩
      intro j hj
      split
      · subst j; omega
      · have hj' : j ∈ is := (List.mem_cons.mp hj).resolve_left (by assumption)
        have := component is f tail j hj'
        have := tail j hj'
        omega

theorem reverse (w : Model) (y : Open) (x : Matrix) (s : shape w) (h : w.allowed y x) :
    ∃ a : Pick, legal w y a ∧ ∀ j ∈ w.clients, ∀ i ∈ w.sites, x j i = shipments a j i := by
  have rows : ∀ j, ∃ u : Nat, j ∈ w.clients →
      u ∈ w.sites ∧ y u = true ∧ ∀ i ∈ w.sites, x j i = if i = u then 1 else 0 := by
    intro j
    by_cases hj : j ∈ w.clients
    · obtain ⟨nn,eq⟩ := h.2 j hj
      obtain ⟨u,hu,row⟩ := one _ _ nn (eq.trans (s.2 j hj))
      refine ⟨u,fun _ => ⟨hu,?_,row⟩⟩
      have pos := row u hu
      simp at pos
      have le : x j u ≤ w.load x u :=
        component w.clients (fun k => x k u) (fun k hk => (h.2 k hk).1 u hu) j hj
      have cap := (h.1 u hu).2
      cases hy : y u with
      | true => rfl
      | false => simp [hy] at cap; omega
    · exact ⟨0, fun hq => False.elim (hj hq)⟩
  let a := fun j => Classical.choose (rows j)
  have spec := fun j hj => Classical.choose_spec (rows j) hj
  exact ⟨a, fun j hj => ⟨(spec j hj).1,(spec j hj).2.1⟩, fun j hj => (spec j hj).2.2⟩

theorem transfer (w : Model) (s : shape w) (b : Int) (lo : w.Lower b) :
    ∀ y a, legal w y a → b ≤ value w y a := by
  intro y a ha
  obtain ⟨ok,eq⟩ := forward w y a s ha
  rw [←eq]
  exact lo y _ ok

def shapeB (w : Model) : Bool :=
  (w.sites.all fun i => decide (w.mode i = none ∧ (w.n : Int) ≤ w.cap i)) &&
  (w.clients.all fun j => decide (w.demand j = 1))

def legalB (w : Model) (y : Open) (a : Pick) : Bool :=
  w.clients.all fun j => decide (a j ∈ w.sites ∧ y (a j) = true)

def Claim (w : Model) (y : Open) (a : Pick) (amount : Int) : Prop :=
  shape w ∧ legal w y a ∧ value w y a = amount ∧
  w.allowed y (shipments a) ∧ w.objective y (shipments a) = amount ∧
  (∀ z x, w.allowed z x → ∃ b, legal w z b ∧
    ∀ j ∈ w.clients, ∀ i ∈ w.sites, x j i = shipments b j i) ∧
  (∀ l, w.Lower l → ∀ z b, legal w z b → l ≤ value w z b)

theorem check (w : Model) (y : Open) (a : Pick) (amount : Int)
    (s : shapeB w = true) (ok : legalB w y a = true) (eq : value w y a = amount) :
    Claim w y a amount := by
  have sh : shape w := by
    simpa only [shapeB,shape,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] using s
  have leg : legal w y a := by
    simpa only [legalB,legal,List.all_eq_true,decide_eq_true_eq] using ok
  obtain ⟨allowed,cost⟩ := forward w y a sh leg
  exact ⟨sh, leg, eq, allowed, cost.trans eq, fun z x => reverse w z x sh, transfer w sh⟩

end UnitLocation
