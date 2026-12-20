import ORProof.Semantics

/- A separation loop may add ANY violated scenario. The host is immutable.
   Only the restricted solver is an assumption of the family theorem. -/
namespace ORProof.Separation
open Semantics

abbrev Active := List Scenario
abbrev Answer := Option (Point × Int)

def restrict (t : Task) (a : Active) : Task := {t with scenarios := a}

def Admissible (t : Task) (a : Active) : Prop :=
  a ≠ [] ∧ a.Nodup ∧ a ⊆ t.scenarios

def passes (s : Scenario) : Answer → Bool
  | none => true
  | some (x,_) => accepts s x

def Cut (t : Task) (a : Active) (r : Answer) (s : Scenario) : Prop :=
  s ∈ t.scenarios ∧ s ∉ a ∧ passes s r = false

theorem project (t : Task) (a : Active) (sub : a ⊆ t.scenarios) (x : Point)
    (hx : (problem t).feasible () x) : (problem (restrict t a)).feasible () x :=
  ⟨hx.1, List.all_eq_true.mpr fun s hs => List.all_eq_true.mp hx.2 s (sub hs)⟩

/-- Each restricted optimum gives a bound, even before it is safe to return. -/
theorem retained (t : Task) (a : Active) (sub : a ⊆ t.scenarios)
    (x : Point) (v : Int) (h : Claim (restrict t a) x v) :
    ∀ y, (problem t).feasible () y → better t v (cost t y) = true := by
  intro y hy
  rw [← h.2.1]
  exact h.2.2.2 y (project t a sub y hy)

theorem conflict (t : Task) (v cap : Int) (dir : t.direction = "minimize")
    (lb : ∀ y, (problem t).feasible () y → better t v (cost t y) = true)
    (gt : cap < v) : ¬ ∃ y, (problem t).feasible () y ∧ cost t y ≤ cap := by
  rintro ⟨y, hy, le⟩
  have lower := lb y hy
  simp [better, dir] at lower
  omega

theorem passes_active (t : Task) (a : Active) (r : Answer)
    (h : Requested (restrict t a) r) : ∀ s ∈ a, passes s r = true := by
  intro s hs
  rcases r with _ | ⟨x,v⟩
  · rfl
  · simp only [Requested] at h
    split at h
    · exact List.all_eq_true.mp h.2.2.1.2 s hs
    · exact List.all_eq_true.mp h.2.2 s hs

theorem finish (t : Task) (a : Active) (r : Answer) (validHost : valid t = true)
    (sub : a ⊆ t.scenarios) (h : Requested (restrict t a) r)
    (ok : t.scenarios.all (fun s => passes s r) = true) : Requested t r := by
  rcases r with _ | ⟨x,v⟩
  · exact ⟨validHost, fun y hy => h.2 y (project t a sub y hy)⟩
  · simp only [Requested, restrict] at h ⊢
    split at h <;> rename_i dir
    · rw [if_pos dir]
      exact ⟨validHost, h.2.1, Optimization.close (problem t) (retained t a sub x v h)
        ⟨h.2.2.1.1, ok⟩ h.2.1⟩
    · rw [if_neg dir]
      exact ⟨validHost, h.2.1, ok⟩

def missing (a : Active) (ss : List Scenario) := (ss.filter fun s => decide (s ∉ a)).length

theorem decrease (a ss : Active) (s : Scenario) (fresh : s ∉ a) (mem : s ∈ ss) :
    missing (s :: a) ss < missing a ss := by
  have aux : ∀ l : Active, missing (s :: a) l ≤ missing a l ∧
      (s ∈ l → missing (s :: a) l < missing a l) := by
    intro l
    induction l with
    | nil => simp [missing]
    | cons u us ih =>
      by_cases same : u = s
      · subst u
        simp [missing, fresh] at ih ⊢
        omega
      · by_cases old : u ∈ a <;>
          simpa [missing, old, same, Ne.symm same] using ih
  exact (aux ss).2 mem

def machine (t : Task) (solve : Active → Answer) : Loop.Machine Active Scenario Answer where
  safe := Admissible t
  guard := fun a => ¬ t.scenarios.all (fun s => passes s (solve a)) = true
  allowed := fun a s => Cut t a (solve a) s
  step := fun a s => s :: a
  answer := solve

theorem obligations (t : Task) (solve : Active → Answer) (v : valid t = true)
    (oracle : ∀ a, Admissible t a → Requested (restrict t a) (solve a)) :
    Loop.Obligations (machine t solve) (Requested t) (Admissible t)
      (fun a => missing a t.scenarios) := by
  constructor
  · exact fun _ h => h
  · intro a h bad
    change ¬ t.scenarios.all _ = true at bad
    rw [List.all_eq_true] at bad
    obtain ⟨s, hs⟩ := Classical.not_forall.mp bad
    obtain ⟨mem, failed⟩ := Classical.not_imp.mp hs
    exact ⟨s, mem, fun haveS => failed (passes_active t a _ (oracle a h) s haveS),
      Bool.eq_false_iff.mpr failed⟩
  · intro a s h _ cut
    exact ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨cut.2.1, h.2.1⟩,
      List.cons_subset.mpr ⟨cut.1, h.2.2⟩⟩
  · intro a s _ _ cut
    exact decrease a t.scenarios s cut.2.1 cut.1
  · intro a h done
    exact finish t a _ v h.2.2 (oracle a h) (Classical.byContradiction done)

/-- Includes the final exit visit. No tie-breaking or first-cut policy is assumed. -/
theorem total (t : Task) (solve : Active → Answer) (v : valid t = true)
    (oracle : ∀ a, Admissible t a → Requested (restrict t a) (solve a))
    (a : Active) (init : Admissible t a) :
    Loop.Within (machine t solve) (Requested t) (missing a t.scenarios + 1) a :=
  Loop.sound _ _ (obligations t solve v oracle) a init


private theorem named (ss : Active) (u v : Scenario)
    (nodup : (ss.map Scenario.name).Nodup) (hu : u ∈ ss) (hv : v ∈ ss)
    (he : u.name = v.name) : u = v := by
  induction ss with
  | nil => simp at hu
  | cons s ss ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at nodup
    rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
    · rfl
    · exact False.elim (nodup.1 ⟨v, hv', he.symm⟩)
    · exact False.elim (nodup.1 ⟨u, hu', he⟩)
    · exact ih nodup.2 hu' hv'

private theorem names_subset (ss a : Active) (nd : (ss.map Scenario.name).Nodup)
    (ha : a.Nodup) (sub : a ⊆ ss) : (a.map Scenario.name).Nodup := by
  induction a with
  | nil => simp
  | cons s a ih =>
    obtain ⟨hs, ha⟩ := List.nodup_cons.mp ha
    obtain ⟨mem, sub⟩ := List.cons_subset.mp sub
    refine List.nodup_cons.mpr ⟨?_, ih ha sub⟩
    rintro h
    obtain ⟨x,hx,e⟩ := List.mem_map.mp h
    exact hs ((named ss x s nd (sub hx) mem e) ▸ hx)

theorem valid_restrict (t : Task) (a : Active) (v : valid t = true) (h : Admissible t a) :
    valid (restrict t a) = true := by
  simp only [valid, restrict, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true, List.isEmpty_eq_false_iff] at v ⊢
  obtain ⟨⟨⟨⟨⟨⟨unchanged, _⟩, vars⟩, names⟩, obj⟩, bounds⟩, rows⟩ := v
  exact ⟨⟨⟨⟨⟨⟨unchanged, by simp [h.1]⟩, vars⟩, names_subset _ _ names h.2.1 h.2.2⟩, obj⟩, bounds⟩,
    fun s hs => rows s (h.2.2 hs)⟩

/-- Finite exact oracle. Break ties in the original box order. -/
def pick (t : Task) : List Point → Option Point
  | [] => none
  | x :: xs =>
    match pick t xs with
    | none => some x
    | some y => if better t (cost t x) (cost t y) then some x else some y

def Best (t : Task) (xs : List Point) : Option Point → Prop
  | none => xs = []
  | some x => x ∈ xs ∧ ∀ y ∈ xs, better t (cost t x) (cost t y) = true

theorem pick_spec (t : Task) (xs : List Point) : Best t xs (pick t xs) := by
  have refl : ∀ x, better t x x = true := by intro x; simp [better]
  have trans : ∀ x y z, better t x y → better t y z → better t x z := by
    intro x y z
    unfold better
    split <;> simp <;> omega
  have rev : ∀ x y, ¬ better t x y = true → better t y x = true := by
    intro x y
    unfold better
    split <;> simp <;> omega
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [pick]
    cases e : pick t xs with
    | none =>
      rw [e] at ih
      change xs = [] at ih
      simp [Best, ih, refl]
    | some y =>
      rw [e] at ih
      obtain ⟨mem, opt⟩ := ih
      simp only
      split
      · rename_i h
        refine ⟨List.mem_cons_self, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact refl _
        · exact trans _ _ _ h (opt z hz)
      · rename_i h
        refine ⟨List.mem_cons_of_mem _ mem, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact rev _ _ h
        · exact opt z hz

def feasiblePoints (t : Task) := (box t.variables).filter (safe t)

theorem membership (t : Task) (x : Point) :
    x ∈ feasiblePoints t ↔ (problem t).feasible () x := by
  simp only [feasiblePoints, List.mem_filter, coverage, problem]

def exactSolve (t : Task) : Answer :=
  (pick t (feasiblePoints t)).map fun x => (x, cost t x)

theorem exact_spec (t : Task) (v : valid t = true) : Requested t (exactSolve t) := by
  have h := pick_spec t (feasiblePoints t)
  unfold exactSolve
  cases e : pick t (feasiblePoints t) with
  | none =>
    rw [e] at h
    change feasiblePoints t = [] at h
    refine ⟨v, ?_⟩
    intro x hx
    have mem := (membership t x).mpr hx
    simp [h] at mem
  | some x =>
    rw [e] at h
    obtain ⟨mem,opt⟩ := h
    have hx := (membership t x).mp mem
    simp only [Option.map, Requested]
    split
    · exact ⟨v, rfl, hx, fun y hy => opt y ((membership t y).mpr hy)⟩
    · exact ⟨v, hx⟩

theorem finite_total (t : Task) (v : valid t = true) (a : Active) (h : Admissible t a) :
    Loop.Within (machine t (fun b => exactSolve (restrict t b))) (Requested t)
      (missing a t.scenarios + 1) a :=
  total t _ v (fun b hb => exact_spec _ (valid_restrict t b v hb)) a h

theorem start (t : Task) (a : Active) (ne : a ≠ []) (nd : a.Nodup)
    (sub : a.all (fun s => decide (s ∈ t.scenarios)) = true) : Admissible t a :=
  ⟨ne, nd, fun _ hs => of_decide_eq_true (List.all_eq_true.mp sub _ hs)⟩

theorem extend (t : Task) (a : Active) (r : Answer) (s : Scenario)
    (prev : Admissible t a) (cut : Cut t a r s) : Admissible t (s :: a) :=
  ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨cut.2.1, prev.2.1⟩,
    List.cons_subset.mpr ⟨cut.1, prev.2.2⟩⟩

end ORProof.Separation
