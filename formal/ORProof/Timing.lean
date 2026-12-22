import ORProof.Delivery

/- The released information is a prefix of actual capacity values. Scenario
   identifiers label evidence, never a decision key. -/
namespace ORProof.Timing
open Lean ORProof.Semantics ORProof.Delivery

abbrev Signal := List Nat
abbrev Policy := Signal → Schedule

def seen (k : Nat) (c : CaseData) := c.capacity.take k

def Fits (s : Source) (a : Schedule) (c : CaseData) :=
  delivered (s.shifts.length - 2) s.orders a ∧ allowed s a c = true

def Works (s : Source) (k : Nat) (π : Policy) : Prop :=
  ∀ c ∈ s.scenarios, Fits s (π (seen k c)) c

def choices (s : Source) (k : Nat) (u : Signal) : List Schedule :=
  ((box (s.orders.map variableOf)).map (expand s)).filter fun a =>
    s.scenarios.all fun c => decide (seen k c ≠ u) || allowed s a c

/-- All original schedules (and only those) that work throughout the observation class. -/
theorem choices_exact (s : Source) (k : Nat) (u : Signal) (a : Schedule) :
    a ∈ choices s k u ↔ delivered (s.shifts.length - 2) s.orders a ∧
      ∀ c ∈ s.scenarios, seen k c = u → allowed s a c = true := by
  simp only [choices,List.mem_filter,List.mem_map,coverage,List.all_eq_true,Bool.or_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,good⟩
    exact ⟨(restore _ s.orders p hp).1, fun c hc eq => (good c hc).resolve_left (fun ne => ne eq)⟩
  · rintro ⟨h,ok⟩
    obtain ⟨dom,back⟩ := project _ _ _ h
    exact ⟨⟨first a,dom,back⟩, fun c hc => if e : seen k c = u then .inr (ok c hc e) else .inl e⟩

theorem common_exact (s : Source) (a : Schedule) :
    a ∈ choices s 0 [] ↔ Common s a := by
  simp [choices_exact,Common,seen]

theorem unique_common (s : Source) (one : (choices s 0 []).length = 1) :
    ∃ a, Common s a ∧ ∀ b, Common s b → b = a := by
  obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp one
  simp only [← common_exact, ha, List.mem_singleton]
  exact ⟨a,rfl,fun _ h => h⟩

def possible (s : Source) (k : Nat) :=
  s.scenarios.all fun c => !(choices s k (seen k c)).isEmpty

def choose (s : Source) (k : Nat) : Policy :=
  fun u => (choices s k u).headD []

theorem necessary (s : Source) (k : Nat) (π : Policy) (h : Works s k π)
    (c : CaseData) (hc : c ∈ s.scenarios) :
    π (seen k c) ∈ choices s k (seen k c) := by
  apply (choices_exact ..).mpr
  refine ⟨(h c hc).1, ?_⟩
  intro d hd e
  rw [← e]
  exact (h d hd).2

theorem chosen (s : Source) (k : Nat) (h : possible s k = true) :
    Works s k (choose s k) := by
  intro c hc
  have ok := List.all_eq_true.mp h c hc
  have mem : choose s k (seen k c) ∈ choices s k (seen k c) := by
    unfold choose
    cases eq : choices s k (seen k c) <;> simp_all
  obtain ⟨d,f⟩ := (choices_exact ..).mp mem
  exact ⟨d,f c hc rfl⟩

theorem exists_policy (s : Source) (k : Nat) :
    possible s k = true ↔ ∃ π, Works s k π := by
  constructor
  · exact fun h => ⟨_,chosen s k h⟩
  · rintro ⟨π,h⟩
    apply List.all_eq_true.mpr
    intro c hc
    have mem := necessary s k π h c hc
    cases eq : choices s k (seen k c) <;> simp_all

theorem before (s : Source) (nonempty : s.scenarios ≠ []) :
    possible s 0 = true ↔ ∃ a, Common s a := by
  rw [exists_policy]
  constructor
  · rintro ⟨π,h⟩
    obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact ⟨π [], (common_exact ..).mp (by simpa [seen] using necessary s 0 π h c hc)⟩
  · rintro ⟨a,d,all⟩
    exact ⟨fun _ => a, fun c hc => ⟨d,all c hc⟩⟩

theorem after (s : Source) (width : ∀ c ∈ s.scenarios, c.capacity.length = 2) :
    possible s 2 = true ↔ ∀ c ∈ s.scenarios, ∃ a, Fits s a c := by
  constructor
  · intro h c hc
    exact ⟨_,chosen s 2 h c hc⟩
  · intro h
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨a,d,ok⟩ := h c hc
    have mem : a ∈ choices s 2 (seen 2 c) := by
      refine (choices_exact ..).mpr ⟨d,?_⟩
      intro b hb eq
      have full : ∀ t ∈ s.scenarios, seen 2 t = t.capacity := by
        intro t ht
        unfold seen
        rw [List.take_of_length_le (by rw [width t ht]; exact Nat.le_refl _)]
      rw [full _ hb,full _ hc] at eq
      simpa only [allowed,eq] using ok
    cases eq : choices s 2 (seen 2 c) <;> simp_all

theorem distinct_box (vs : List Variable) : (box vs).Nodup := by
  induction vs with
  | nil => simp [box]
  | cons v vs ih =>
    rw [box, List.Nodup, List.pairwise_flatMap]
    constructor
    · intro i _
      rw [List.pairwise_map]
      exact List.Pairwise.imp (by simp) ih
    · apply List.Pairwise.imp _ List.nodup_range
      intro i j ne x hx y hy eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      simp at eq
      exact ne (by omega)

theorem distinct (s : Source) (k : Nat) (u : Signal) :
    (choices s k u).Nodup := by
  unfold choices List.Nodup
  apply List.Pairwise.filter
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (distinct_box _)
  intro p q hp hq ne same
  have back := congrArg first same
  unfold expand at back
  rw [(restore _ _ _ ((coverage _ _).mp hp)).2,
      (restore _ _ _ ((coverage _ _).mp hq)).2] at back
  exact ne back

structure Row where
  scenario : String
  visible : Signal
  count : Nat
  witness : Option Schedule
  deriving FromJson, ToExpr, DecidableEq

structure Profile where
  stage : Nat
  feasible : Bool
  observations : List Row
  deriving FromJson, ToExpr, DecidableEq

def profile (s : Source) (k : Nat) : Profile :=
  ⟨k,possible s k,s.scenarios.map fun c =>
    let as := choices s k (seen k c)
    ⟨c.name,seen k c,as.length,as.head?⟩⟩

def atFirst (s : Source) : Option Nat → Bool
  | some k => decide (k ≤ 2) && possible s k &&
      (List.range k).all (fun j => !possible s j)
  | none => (List.range 3).all (fun j => !possible s j)

def Earliest (s : Source) : Option Nat → Prop
  | some k => k ≤ 2 ∧ (∃ π, Works s k π) ∧ ∀ j < k, ¬∃ π, Works s j π
  | none => ∀ j ≤ 2, ¬∃ π, Works s j π

theorem earliest_exact (s : Source) (k : Option Nat) :
    atFirst s k = true ↔ Earliest s k := by
  cases k <;> simp only [atFirst, Earliest, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.not_eq_true', ← exists_policy]
  · simp [Nat.lt_succ_iff]
  · simp [and_assoc]

structure Submission where
  schema : String
  binding : String
  stage : Nat
  allocations : List (String × Schedule)
  deriving FromJson, ToExpr

def act (s : Source) (p : Submission) : Policy := fun u =>
  (((s.scenarios.zip p.allocations).map fun (c,entry) =>
    (seen p.stage c,entry.2)).lookup u).getD []

def outputs (s : Source) (p : Submission) :=
  s.scenarios.map fun c => (c.name, act s p (seen p.stage c))

def check (s : Source) (p : Submission) :=
  decide (p.stage ≤ 2 ∧ outputs s p = p.allocations) &&
  s.scenarios.all fun c =>
    decide (act s p (seen p.stage c) ∈ choices s p.stage (seen p.stage c))

theorem submitted (s : Source) (p : Submission) (ok : check s p = true) :
    p.stage ≤ 2 ∧ outputs s p = p.allocations ∧ Works s p.stage (act s p) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  refine ⟨ok.1.1,ok.1.2,?_⟩
  intro c hc
  obtain ⟨d,f⟩ := (choices_exact ..).mp (of_decide_eq_true (List.all_eq_true.mp ok.2 c hc))
  exact ⟨d,f c hc rfl⟩

elab "readProfiles " raw:str : term => do
  match Json.parse raw.getString >>= (fromJson? (α := List Profile)) with
  | .ok v => return toExpr v
  | .error e => throwError e

elab "readSubmission " raw:str : term => do
  match Json.parse raw.getString >>= (fromJson? (α := Submission)) with
  | .ok v => return toExpr v
  | .error e => throwError e

theorem later {s : Source} {k j : Nat} (le : k ≤ j) (h : possible s k = true) :
    possible s j = true := by
  obtain ⟨π,ok⟩ := (exists_policy s k).mp h
  refine (exists_policy s j).mpr ⟨fun u => π (u.take k),?_⟩
  intro c hc
  simpa only [seen,List.take_take,Nat.min_eq_left le] using ok c hc

theorem blocked {s : Source} {k : Nat} {c : CaseData} (hc : c ∈ s.scenarios)
    (empty : choices s k (seen k c) = []) : ¬ ∃ π, Works s k π := by
  rintro ⟨π,h⟩
  have mem := necessary s k π h c hc
  simp [empty] at mem

/-- A post-revelation solution cannot fill a missing prior commitment. -/
theorem separation (s : Source) (nonempty : s.scenarios ≠ [])
    (width : ∀ c ∈ s.scenarios, c.capacity.length = 2)
    (initial : possible s 0 = false) (observed : possible s 2 = true) :
    (¬∃ a, Common s a) ∧ ∀ c ∈ s.scenarios, ∃ a, Fits s a c := by
  refine ⟨?_, (after s width).mp observed⟩
  rw [← before s nonempty, initial]
  decide

end ORProof.Timing
