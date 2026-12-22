import ORProof.Audit

/- A cut is a procedure entry or a loop head. Calling a cut is administrative:
   one tick is inserted for each actual program block, including calls and returns. -/
namespace ORProof.FamilyCost

inductive Code (S R : Type) where
  | done (result : R)
  | stuck
  | tick (next : Code S R)
  | test (b : Bool) (yes no : Code S R)
  | both (left right : Code S R)
  | invoke (target : S) (resume : R → Code S R)

variable {S R : Type} {body : S → Code S R}

/-- Unbounded big-step executions. No invariant or budget is assumed here. -/
inductive Runs (body : S → Code S R) : Code S R → R → Nat → Prop where
  | done (r) : Runs body (.done r) r 0
  | tick {c r n} : Runs body c r n → Runs body (.tick c) r (n+1)
  | yes {b : Bool} {l h r n} : b → Runs body l r n → Runs body (.test b l h) r n
  | no {b : Bool} {l h r n} : ¬b → Runs body h r n → Runs body (.test b l h) r n
  | left {l h r n} : Runs body l r n → Runs body (.both l h) r n
  | right {l h r n} : Runs body h r n → Runs body (.both l h) r n
  | invoke {s k x r m n} : Runs body (body s) x m → Runs body (k x) r n →
      Runs body (.invoke s k) r (m+n)

/-- Finite derivation required for both arms and for every possible callee result. -/
inductive Total (body : S → Code S R) : Code S R → Prop where
  | done (r) : Total body (.done r)
  | tick {c} : Total body c → Total body (.tick c)
  | test {b : Bool} {l h} : (b → Total body l) → (¬b → Total body h) → Total body (.test b l h)
  | both {l h} : Total body l → Total body h → Total body (.both l h)
  | invoke {s k} : Total body (body s) →
      (∀ x m, Runs body (body s) x m → Total body (k x)) → Total body (.invoke s k)

theorem progress {c : Code S R} (safe : Total body c) : ∃ y n, Runs body c y n := by
  induction safe with
  | done r => exact ⟨_,_,.done r⟩
  | tick _ ih =>
    obtain ⟨_,_,run⟩ := ih
    exact ⟨_,_,.tick run⟩
  | @test b _ _ _ _ l h =>
    by_cases hb : b
    · obtain ⟨_,_,run⟩ := l hb
      exact ⟨_,_,.yes hb run⟩
    · obtain ⟨_,_,run⟩ := h hb
      exact ⟨_,_,.no hb run⟩
  | both _ _ l _ =>
    obtain ⟨_,_,run⟩ := l
    exact ⟨_,_,.left run⟩
  | invoke _ _ call cont =>
    obtain ⟨x,m,run⟩ := call
    obtain ⟨_,_,tail⟩ := cont x m run
    exact ⟨_,_,.invoke run tail⟩

structure Spec (S R : Type) where
  pre : S → Prop
  post : S → R → Prop
  budget : S → Int

def Valid (body : S → Code S R) (post : R → Prop) (balance : Int) (c : Code S R) : Prop :=
  Total body c ∧ ∀ r n, Runs body c r n → post r ∧ (n : Int) ≤ balance

/-- The parent's original budget controls induction. Its remaining balance pays
    for every call, including calls that follow another call in the same frame. -/
def wp (a : Spec S R) (parent : Int) (post : R → Prop) : Code S R → Int → Prop
  | .done r, b => post r ∧ 0 ≤ b
  | .stuck, _ => False
  | .tick c, b => wp a parent post c (b-1)
  | .test cond l h, b => (cond → wp a parent post l b) ∧ (¬cond → wp a parent post h b)
  | .both l h, b => wp a parent post l b ∧ wp a parent post h b
  | .invoke s k, b =>
    a.pre s ∧ a.budget s < parent ∧
      ∀ x, a.post s x → wp a parent post (k x) (b - a.budget s)

theorem segment {a : Spec S R} {parent : Int} {post : R → Prop}
    (calls : ∀ s, a.pre s → a.budget s < parent →
      Valid body (a.post s) (a.budget s) (body s))
    {c : Code S R} {b : Int} (ok : wp a parent post c b) : Valid body post b c := by
  induction c generalizing b with
  | done x =>
    refine ⟨.done x, ?_⟩
    intro _ _ run
    cases run
    exact ok
  | stuck => exact False.elim ok
  | tick c ih =>
    obtain ⟨safe,good⟩ := ih (b := b-1) ok
    refine ⟨.tick safe, ?_⟩
    intro x n run
    cases run with
    | tick r =>
      obtain ⟨hx,le⟩ := good _ _ r
      exact ⟨hx, by omega⟩
  | test cond l h il ih =>
    rw [wp] at ok
    refine ⟨.test (fun t => (il (ok.1 t)).1) (fun t => (ih (ok.2 t)).1), ?_⟩
    intro x n run
    cases run with
    | yes t r => exact (il (ok.1 t)).2 _ _ r
    | no t r => exact (ih (ok.2 t)).2 _ _ r
  | both l h il ih =>
    rw [wp] at ok
    refine ⟨.both (il ok.1).1 (ih ok.2).1, ?_⟩
    intro x n run
    cases run with
    | left r => exact (il ok.1).2 _ _ r
    | right r => exact (ih ok.2).2 _ _ r
  | invoke s k ih =>
    rw [wp] at ok
    obtain ⟨hs,lt,cont⟩ := ok
    obtain ⟨safe,good⟩ := calls s hs lt
    refine ⟨.invoke safe (fun x m r => (ih x (cont x (good x m r).1)).1), ?_⟩
    intro r n run
    cases run with
    | invoke sub tail =>
      obtain ⟨hx,cost⟩ := good _ _ sub
      obtain ⟨out,le⟩ := (ih _ (cont _ hx)).2 _ _ tail
      exact ⟨out, by omega⟩

def Obligations (body : S → Code S R) (a : Spec S R) : Prop :=
  ∀ s, a.pre s → 0 ≤ a.budget s ∧ wp a (a.budget s) (a.post s) (body s) (a.budget s)

theorem sound {a : Spec S R} (proof : Obligations body a) (s : S) (pre : a.pre s) :
    Valid body (a.post s) (a.budget s) (body s) := by
  suffices ∀ n : Nat, ∀ t, a.pre t → a.budget t < n →
      Valid body (a.post t) (a.budget t) (body t) from
    this ((a.budget s).toNat+1) s pre (by omega)
  intro n
  induction n with
  | zero =>
    intro t ht lt
    have := (proof t ht).1
    omega
  | succ n ih =>
    intro t ht lt
    exact segment (fun u hu decrease => ih u hu (by omega)) (proof t ht).2


abbrev Outputs (R : Type) := List (R × Nat)

def resumeAll (next : R → Option (Outputs R)) : Outputs R → Option (Outputs R)
  | [] => some []
  | (x,m)::xs => do
    let first ← next x
    let rest ← resumeAll next xs
    return first.map (fun y => (y.1,m+y.2)) ++ rest

/-- The same result may arise at different costs. Keep order and multiplicity. -/
def compute (body : S → Code S R) : Nat → Code S R → Option (Outputs R)
  | 0,_ => none
  | _+1, .stuck => none
  | _+1, .done r => some [(r,0)]
  | n+1, .tick c => (compute body n c).map (List.map fun y => (y.1,y.2+1))
  | n+1, .test b l h => compute body n (if b then l else h)
  | n+1, .both l h => do
    return (← compute body n l) ++ (← compute body n h)
  | n+1, .invoke s k => do
    let rs ← compute body n (body s)
    resumeAll (fun x => compute body n (k x)) rs

theorem resume_spec {next : R → Option (Outputs R)} {xs ys : Outputs R}
    (ok : resumeAll next xs = some ys) :
    (∀ x m, (x,m) ∈ xs → ∃ vs, next x = some vs) ∧
    (∀ y n, (y,n) ∈ ys ↔ ∃ x m z vs, (x,m) ∈ xs ∧ next x = some vs ∧ (y,z) ∈ vs ∧ m+z = n) := by
  induction xs generalizing ys with
  | nil => simp [resumeAll] at ok; simp [ok]
  | cons a xs ih =>
    obtain ⟨w,t⟩ := a
    cases hv : next w with
    | none => simp [resumeAll,hv] at ok
    | some vs =>
      cases hu : resumeAll next xs with
      | none => simp [resumeAll,hv,hu] at ok
      | some us =>
        simp [resumeAll,hv,hu] at ok
        subst ys
        obtain ⟨live,mem⟩ := ih hu
        constructor
        · intro x m e
          rcases List.mem_cons.mp e with eq | e
          · cases eq; exact ⟨vs,hv⟩
          · exact live x m e
        · intro y n
          rw [List.mem_append,List.mem_map,mem]
          constructor
          · rintro (⟨⟨a,b⟩,ha,eq⟩ | ⟨x,m,z,ls,hx,tail⟩)
            · cases eq
              exact ⟨w,t,b,vs,List.mem_cons_self,hv,ha,rfl⟩
            · exact ⟨x,m,z,ls,List.mem_cons_of_mem _ hx,tail⟩
          · rintro ⟨x,m,z,ls,hx,hl,hz,eq⟩
            rcases List.mem_cons.mp hx with a | a
            · cases a
              rw [hv] at hl
              cases hl
              exact Or.inl ⟨(y,z),hz,by simp [eq]⟩
            · exact Or.inr ⟨x,m,z,ls,a,hl,hz,eq⟩

theorem compute_exact {n : Nat} {c : Code S R} {xs : Outputs R}
    (ok : compute body n c = some xs) : ∀ y t, (y,t) ∈ xs ↔ Runs body c y t := by
  induction n generalizing c xs with
  | zero => simp [compute] at ok
  | succ n ih =>
    intro y t
    cases c with
    | stuck => simp [compute] at ok
    | done r =>
      simp [compute] at ok
      subst xs
      constructor
      · intro h; cases List.mem_singleton.mp h; exact .done _
      · intro run; cases run; exact List.mem_singleton.mpr rfl
    | tick c =>
      cases hc : compute body n c with
      | none => simp [compute,hc] at ok
      | some vs =>
        simp [compute,hc] at ok
        subst xs
        rw [List.mem_map]
        constructor
        · rintro ⟨⟨x,m⟩,hm,eq⟩
          cases eq
          exact .tick ((ih hc x m).mp hm)
        · intro h
          cases h with
          | tick r => exact ⟨(_, _),(ih hc _ _).mpr r,rfl⟩
    | test b l h =>
      cases b <;> simp [compute] at ok
      · rw [ih ok]
        exact ⟨.no (by decide), fun r => by cases r <;> simp_all⟩
      · rw [ih ok]
        exact ⟨.yes rfl, fun r => by cases r <;> simp_all⟩
    | both l h =>
      cases hl : compute body n l with
      | none => simp [compute,hl] at ok
      | some ls =>
        cases hh : compute body n h with
        | none => simp [compute,hl,hh] at ok
        | some hs =>
          simp [compute,hl,hh] at ok
          subst xs
          rw [List.mem_append, ih hl, ih hh]
          exact ⟨fun r => r.elim Runs.left Runs.right,fun r => by cases r <;> simp_all⟩
    | invoke s k =>
      cases hv : compute body n (body s) with
      | none => simp [compute,hv] at ok
      | some vs =>
        simp [compute,hv] at ok
        obtain ⟨live,mem⟩ := resume_spec ok
        rw [mem]
        constructor
        · rintro ⟨x,m,z,ls,hx,hl,hz,rfl⟩
          exact .invoke ((ih hv x m).mp hx) ((ih hl y z).mp hz)
        · intro r
          cases r with
          | invoke sub tail =>
            have e := (ih hv _ _).mpr sub
            obtain ⟨ls,hl⟩ := live _ _ e
            exact ⟨_,_,_,ls,e,hl,(ih hl _ _).mpr tail,rfl⟩

end ORProof.FamilyCost
