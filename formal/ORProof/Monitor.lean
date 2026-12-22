import ORProof.Structured

namespace ORProof.Monitor
open Structured
noncomputable section

/-- An instrumented computation with a proof that dropping the event log
    preserves and reflects every successful result of the computation. -/
structure Program (S E : Type) where
  code : Code S
  run : S → List E → Option (S × List E)
  sound : ∀ s es t log, run s es = some (t, log) → code s = some t
  complete : ∀ s es t, code s = some t → ∃ log, run s es = some (t, log)

variable {S E : Type}

def skip : Program S E where
  code := some
  run s es := some (s, es)
  sound := by intro s es t log h; simp_all
  complete := by intro s es t h; exact ⟨es, by simp_all⟩

def atom (ok : S → Prop) (dec : DecidablePred ok) (write : S → S) (event : S → S → E) :
    Program S E where
  code := step ok write
  run s es := @ite _ (ok s) (dec s) (some (write s, event s (write s) :: es)) none
  sound := by
    intro s es t log h
    by_cases valid : ok s
    · rw [if_pos valid] at h
      exact (if_pos valid : step ok write s = some (write s)).trans
        (congrArg some (congrArg Prod.fst (Option.some.inj h)))
    · rw [if_neg valid] at h
      contradiction
  complete := by
    intro s es t h
    by_cases good : ok s
    · simp [step,good] at h
      subst t
      exact ⟨_, if_pos good⟩
    · simp [step,good] at h

def seq (a b : Program S E) : Program S E where
  code := Structured.seq a.code b.code
  run s es := (a.run s es).bind fun (x, ys) => b.run x ys
  sound := by
    intro s es t log h
    cases ha : a.run s es with
    | none => simp [ha] at h
    | some pair =>
      obtain ⟨x, ys⟩ := pair
      simp only [ha, Option.some_bind] at h
      rw [Structured.seq, a.sound _ _ _ _ ha, Option.some_bind]
      exact b.sound _ _ _ _ h
  complete := by
    intro s es t h
    unfold Structured.seq at h
    cases ha : a.code s with
    | none => simp [ha] at h
    | some u =>
      obtain ⟨log,run⟩ := a.complete s es u ha
      simp only [ha,Option.some_bind] at h
      simp only [run,Option.some_bind]
      exact b.complete u log t h

def branch (ok : S → Prop) (valid : DecidablePred ok)
    (test : S → Prop) (dec : DecidablePred test)
    (event : S → Bool → E) (yes no : Program S E) : Program S E where
  code := Structured.branch ok test yes.code no.code
  run s es := @ite _ (ok s) (valid s)
    (@ite _ (test s) (dec s) (yes.run s (event s true :: es)) (no.run s (event s false :: es))) none
  sound := by
    intro s es t log h
    by_cases good : ok s
    · rw [if_pos good] at h
      rw [Structured.branch, if_pos good]
      by_cases go : test s
      · rw [if_pos go] at h ⊢
        exact yes.sound _ _ _ _ h
      · rw [if_neg go] at h ⊢
        exact no.sound _ _ _ _ h
    · rw [if_neg good] at h
      contradiction
  complete := by
    intro s es t h
    by_cases good : ok s
    · rw [if_pos good]
      rw [Structured.branch,if_pos good] at h
      by_cases go : test s
      · rw [if_pos go] at h ⊢
        exact yes.complete _ _ _ h
      · rw [if_neg go] at h ⊢
        exact no.complete _ _ _ h
    · simp [Structured.branch,good] at h

section
variable (ok : S → Prop) (valid : DecidablePred ok)
  (test : S → Prop) (dec : DecidablePred test) (rank : S → Int)
  (event : S → Bool → Int → E) (body : Program S E)

def walk : Nat → S → List E → Option (S × List E)
  | 0, _, _ => none
  | k+1, s, es =>
    letI := valid s
    letI := dec s
    if ok s ∧ 0 ≤ rank s then
      if test s then
        (body.run s (event s true (rank s) :: es)).bind fun (x, ys) =>
          if rank x < rank s then walk k x ys else none
      else some (s, event s false (rank s) :: es)
    else none

theorem walk_sound (fuel : Nat) : ∀ s es t log,
    walk ok valid test dec rank event body fuel s es = some (t, log) →
    visit ok test rank body.code fuel s = some t := by
  induction fuel with
  | zero => simp [walk]
  | succ k ih =>
    intro s es t log h
    simp only [walk] at h
    simp only [visit]
    by_cases good : ok s ∧ 0 ≤ rank s
    · rw [if_pos good] at h ⊢
      by_cases go : test s
      · rw [if_pos go] at h ⊢
        cases hb : body.run s (event s true (rank s) :: es) with
        | none => simp [hb] at h
        | some pair =>
          obtain ⟨x, ys⟩ := pair
          simp only [hb, Option.some_bind] at h
          rw [body.sound _ _ _ _ hb, Option.some_bind]
          by_cases lt : rank x < rank s
          · simp only [if_pos lt] at h ⊢
            exact ih _ _ _ _ h
          · simp [lt] at h
      · rw [if_neg go] at h ⊢
        exact congrArg some (congrArg Prod.fst (Option.some.inj h))
    · rw [if_neg good] at h
      contradiction

theorem walk_complete (fuel : Nat) : ∀ s es t,
    visit ok test rank body.code fuel s = some t →
    ∃ log, walk ok valid test dec rank event body fuel s es = some (t, log) := by
  induction fuel with
  | zero => simp [visit]
  | succ k ih =>
    intro s es t h
    simp only [visit] at h
    simp only [walk]
    by_cases good : ok s ∧ 0 ≤ rank s
    · rw [if_pos good] at h ⊢
      by_cases go : test s
      · rw [if_pos go] at h ⊢
        cases hb : body.code s with
        | none => simp [hb] at h
        | some u =>
          obtain ⟨log,run⟩ := body.complete s (event s true (rank s) :: es) u hb
          simp only [hb,Option.some_bind] at h
          simp only [run,Option.some_bind]
          split at h
          · rename_i less
            rw [if_pos less]
            exact ih _ _ _ h
          · contradiction
      · rw [if_neg go] at h ⊢
        exact ⟨_, by rw [Option.some.inj h]⟩
    · rw [if_neg good] at h
      contradiction

def loop : Program S E where
  code := Structured.loop ok test rank body.code
  run s es := walk ok valid test dec rank event body ((rank s).toNat+1) s es
  sound := fun s es t log => walk_sound ok valid test dec rank event body _ s es t log
  complete := fun s es t => walk_complete ok valid test dec rank event body _ s es t

end

def observe {A : Type} (p : Program S E) (s : S) (output : S → A) :=
  (p.run s []).map fun (t, es) => (output t, es.reverse)

theorem agrees {A : Type} (p : Program S E) (s : S) (output : S → A)
    (answer : A) (events : List E) (h : observe p s output = some (answer, events)) :
    ∃ t, p.code s = some t ∧ output t = answer ∧ p.run s [] = some (t, events.reverse) := by
  unfold observe at h
  cases action : p.run s [] with
  | none => simp [action] at h
  | some pair =>
    obtain ⟨t, es⟩ := pair
    rw [action] at h
    have h : output t = answer ∧ es.reverse = events := Prod.mk.inj (Option.some.inj h)
    exact ⟨t, p.sound _ _ _ _ action, h.1, by rw [← h.2, List.reverse_reverse]⟩

end
end ORProof.Monitor
