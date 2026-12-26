import Init

/- T4. A model of one domain in a local revision history.
   Binding values are the *expanded* objects behind successful identity
   checks. The instantiation assumptions are explicit in the paper.
   No ORProof executable or generated module is imported here. -/
namespace T4

variable {F : Type}

/-- An environment includes the allowed axioms and the rules interpreting
    declarations. A sequent may also have temporary module hypotheses. -/
structure Env (F : Type) where
  allowed : F → Prop
  rule : (F → Prop) → F → Prop

inductive Derives (E : Env F) (H : F → Prop) : F → Prop where
  | base {p} : E.allowed p → Derives E H p
  | useHyp {p} : H p → Derives E H p
  | infer {S p} : E.rule S p → (∀ q, S q → Derives E H q) → Derives E H p

def Closed (E : Env F) (p : F) := Derives E (fun _ => False) p

theorem discharge {E : Env F} {H : F → Prop} {p : F}
    (exports : ∀ q, H q → Closed E q) (d : Derives E H p) : Closed E p := by
  induction d with
  | base h => exact .base h
  | useHyp h => exact exports _ h
  | infer r _ ih => exact .infer r ih

/-- Exact criterion when the next root is unrestricted. This can be
    instantiated in a new environment with differently proved exports. -/
theorem all_roots_iff (E : Env F) (H : F → Prop) :
    (∀ p, Derives E H p → Closed E p) ↔ (∀ q, H q → Closed E q) := by
  constructor
  · intro roots q h
    exact roots q (.useHyp h)
  · intro exports _ d
    exact discharge exports d

/-- Failure when an old environment authorizes a fact and a new one does not.
    A root using that fact can be accepted relative to the import only. -/
theorem stale_import :
    ∃ (old new : Env Unit) (H : Unit → Prop),
      (∀ q, H q → Closed old q) ∧ Derives new H () ∧ ¬ Closed new () := by
  refine ⟨⟨fun _ => True, fun _ _ => False⟩,
          ⟨fun _ => False, fun _ _ => False⟩, fun _ => True,
          fun _ _ => .base True.intro, .useHyp True.intro, ?_⟩
  intro d
  cases d with
  | base h => exact h
  | useHyp h => exact h
  | infer h _ => exact h

/-- The same key for changed dependency contents would violate the
    representation assumption. These are values, not digest functions. -/
structure Binding where
  scope : String
  domain : String
  toolchain : String
  policy : List String
  source : String
  declarations : List String
  dependencies : List (String × String)
  deriving DecidableEq

abbrev Audit := List (String × List String)

structure Seal where
  source : String
  artifact : List UInt8
  audit : Audit
  deriving DecidableEq

structure Seed where
  key : Binding
  stamp : Seal

/-- Permission to use a seed is independent of the verdict on its old root. -/
structure Request where
  key : Binding
  presented : Seal
  adjacent : Prop
  eligible : Prop

def Match (s : Seed) (r : Request) : Prop :=
  r.adjacent ∧ r.eligible ∧ s.key = r.key ∧ s.stamp = r.presented

inductive Verdict where
  | accepted (audit : Audit)
  | openGoal
  | failure
  deriving DecidableEq

/-- Models the compared case of crosscheck. Agreement on open goals
    can retain a seed but cannot yield acceptance. -/
def compareRoots (inc cold : Verdict) : Option Verdict :=
  match inc, cold with
  | .accepted a, .accepted b => if a = b then some (.accepted a) else none
  | .openGoal, .openGoal => some .openGoal
  | _, _ => none

theorem agreement (i c : Verdict) (a : Audit)
    (h : compareRoots i c = some (.accepted a)) :
    i = .accepted a ∧ c = .accepted a := by
  cases i <;> cases c <;> try cases h
  rename_i b d
  change (if b = d then some (Verdict.accepted b) else none) = _ at h
  split at h
  · rename_i eq
    cases eq
    cases h
    exact ⟨rfl, rfl⟩
  · contradiction

theorem open_never_accepts (c : Verdict) (a : Audit) :
    compareRoots .openGoal c ≠ some (.accepted a) := by
  cases c <;> intro h <;> cases h

/-- Interface to the fresh, independent module checker. A hypothesis that
    each individual seed is sound is weaker than soundness of a history. -/
structure Checker (F : Type) where
  env : Binding → Env F
  exports : Binding → F → Prop
  fresh : Seed → Prop
  sound : ∀ s, fresh s → ∀ p, exports s.key p → Closed (env s.key) p

variable (C : Checker F)

/-- Reachable cache contents, one domain. The candidate of a successful
    isolation retry must satisfy fresh on its own. Rejected batches have
    no constructor. Dropping the entry covers closure, failure and forks. -/
inductive Reach : Option Seed → Prop where
  | empty : Reach none
  | drop {old} : Reach old → Reach none
  | publish {old s i c v} : Reach old → C.fresh s →
      compareRoots i c = some v → Reach (some s)
  | carry {s r i c v} : Reach (some s) → Match s r →
      compareRoots i c = some v → Reach (some ⟨r.key, r.presented⟩)

def Valid : Option Seed → Prop
  | none => True
  | some s => C.fresh s ∧ ∀ p, C.exports s.key p → Closed (C.env s.key) p

theorem invariant {slot} (h : Reach C slot) : Valid C slot := by
  induction h with
  | empty => trivial
  | drop => trivial
  | publish _ fresh _ _ => exact ⟨fresh, C.sound _ fresh⟩
  | carry _ matched _ ih =>
    simp only [Valid] at ih ⊢
    rw [← matched.2.2.1, ← matched.2.2.2]
    exact ih

/-- Root checking is conditional on the imports; it need not know their
    proofs. The root and its statement can change at every revision. -/
structure Root (C : Checker F) where
  statement : Binding → F
  check : Binding → Seal → Verdict
  sound : ∀ k stamp a, C.fresh ⟨k, stamp⟩ → check k stamp = .accepted a →
    Derives (C.env k) (C.exports k) (statement k)

theorem reconstruction (R : Root C) {s : Seed} {r : Request} {a : Audit}
    (h : Reach C (some s)) (m : Match s r)
    (root : R.check r.key r.presented = .accepted a) :
    Closed (C.env r.key) (R.statement r.key) := by
  have valid : Valid C (some ⟨r.key, r.presented⟩) := by
    rw [← m.2.2.1, ← m.2.2.2]
    exact invariant C h
  exact discharge valid.2 (R.sound _ _ _ valid.1 root)

theorem fresh_root (R : Root C) (s : Seed) {a : Audit}
    (fresh : C.fresh s) (root : R.check s.key s.stamp = .accepted a) :
    Closed (C.env s.key) (R.statement s.key) :=
  discharge (C.sound s fresh) (R.sound _ _ _ fresh root)

theorem guarded (R : Root C) {s : Seed} {r : Request} {a : Audit} {cold : Verdict}
    (h : Reach C (some s)) (m : Match s r)
    (ok : compareRoots (R.check r.key r.presented) cold = some (.accepted a)) :
    Closed (C.env r.key) (R.statement r.key) ∧ cold = .accepted a := by
  obtain ⟨i, c⟩ := agreement _ _ _ ok
  exact ⟨reconstruction C R h m i, c⟩

/-- A rejected or absent incremental comparison cannot improve a cold verdict.
    This describes the public acceptance condition when no root was compared. -/
def decideRoot (inc : Option Verdict) (cold : Verdict) : Option Verdict :=
  match inc with
  | none => some cold
  | some v => compareRoots v cold

theorem cold_backstop {inc : Option Verdict} {cold : Verdict} {a : Audit}
    (ok : decideRoot inc cold = some (.accepted a)) : cold = .accepted a := by
  cases inc with
  | none => exact Option.some.inj ok
  | some v => exact (agreement v cold a ok).2

theorem reject_changed_artifact (s : Seed) (r : Request)
    (changed : s.stamp.artifact ≠ r.presented.artifact) : ¬ Match s r :=
  fun h => changed (congrArg Seal.artifact h.2.2.2)

theorem reject_changed_dependency (s : Seed) (r : Request)
    (changed : s.key.dependencies ≠ r.key.dependencies) : ¬ Match s r :=
  fun h => changed (congrArg Binding.dependencies h.2.2.1)

end T4

#print axioms T4.discharge
#print axioms T4.all_roots_iff
#print axioms T4.stale_import
#print axioms T4.agreement
#print axioms T4.fresh_root
#print axioms T4.invariant
#print axioms T4.reconstruction
#print axioms T4.guarded
#print axioms T4.cold_backstop
#print axioms T4.reject_changed_artifact
#print axioms T4.reject_changed_dependency
#print axioms T4.open_never_accepts
