/- Expression evaluation may read and compare. It may not manufacture an
   instruction, a write, or an indexed update. This also holds inside a menu. -/
namespace ORProof.Meter
open StackMachine StackPaths

def Same (a b : Work) : Prop :=
  b.counts.steps = a.counts.steps ∧ b.counts.writes = a.counts.writes ∧
  b.counts.indexed = a.counts.indexed

def Quiet {α : Type} (act : Eval α) : Prop :=
  ∀ w x u, act w = some (x,u) → Same w u

variable {α β : Type}

theorem quietBind {a : Eval α} {k : α → Eval β} (h : Quiet a) (g : ∀ x, Quiet (k x)) :
    Quiet (a >>= k) := by
  intro w y u e
  simp only [bind,StateT.bind] at e
  cases eq : a w with
  | none => simp [eq] at e
  | some z =>
    obtain ⟨x,v⟩ := z
    simp only [eq,Option.bind] at e
    obtain ⟨r,s,t⟩ := h w x v eq
    obtain ⟨i,j,k⟩ := g x v y u e
    exact ⟨i.trans r,j.trans s,k.trans t⟩

theorem quietFold {fn : α → β → Eval α} (ok : ∀ x i, Quiet (fn x i)) (x : α) (xs : List β) :
    Quiet (xs.foldlM fn x) := by
  induction xs generalizing x with
  | nil =>
    intro w y u e
    change some (x,w) = some (y,u) at e
    cases e
    exact ⟨rfl,rfl,rfl⟩
  | cons i xs ih => exact quietBind (ok x i) ih

private theorem constant (x : α) : Quiet (pure x) := by
  intro w y u e
  change some (x,w) = some (y,u) at e
  cases e
  exact ⟨rfl,rfl,rfl⟩

private theorem check (c : Prop) [Decidable c] : Quiet (guard c) := by
  by_cases h : c
  · simpa [guard,h] using constant ()
  · simp [Quiet,guard,h,failure,StateT.failure]

private theorem get (x : Option α) : Quiet (requireSome x) := by
  cases x with
  | none => simp [Quiet,requireSome]
  | some a => exact constant a

private theorem mark (fn : Event → Event) : Quiet (changeEvent fn) := by
  intro w y u e
  change some ((),{w with event := fn w.event}) = some (y,u) at e
  cases e
  exact ⟨rfl,rfl,rfl⟩

private theorem count (fn : Counts → Counts)
    (h : ∀ c, (fn c).steps = c.steps ∧ (fn c).writes = c.writes ∧ (fn c).indexed = c.indexed) :
    Quiet (modifyCounts fn) := by
  intro w y u e
  change some ((),{w with counts := fn w.counts}) = some (y,u) at e
  cases e
  exact h _

theorem read (p : Program) (f : Frame) (r : Ref) (pos : Option Nat) :
    Quiet (readCell p f r pos) := by
  cases r <;> simp only [readCell]
  · apply quietBind (get _)
    intro xs
    refine quietBind ?_ (fun _ => quietBind (count _ ?_) (fun _ => constant _))
    · exact mark _
    · exact fun _ => ⟨rfl,rfl,rfl⟩
  · exact quietBind (count _ (fun _ => ⟨rfl,rfl,rfl⟩)) (fun _ => get _)

theorem expression (p : Program) (f : Frame) (result : Option Int) (env : List Int) (t : Term) :
    Quiet (evalTerm p f result env t) := by
  induction t generalizing env <;> rw [evalTerm]
  case num => exact constant _
  case load =>
    apply quietBind (read _ _ _ _)
    intro xs
    cases xs with
    | nil => simp [Quiet,failure,StateT.failure]
    | cons x tail =>
      cases tail with
      | nil => exact constant _
      | cons => simp [Quiet,failure,StateT.failure]
  case index r a ih =>
    refine quietBind (ih _) fun _ => quietBind (check _) fun _ => quietBind (read _ _ _ _) fun _ => get _
  case localVar => exact get _
  case result => exact quietBind (count _ (fun _ => ⟨rfl,rfl,rfl⟩)) fun _ => get _
  case bin op a b left right =>
    apply quietBind (left _)
    intro x
    cases op <;> simp only <;> try split
    all_goals first
      | exact constant _
      | exact quietBind (constant _) fun _ => quietBind (right _) fun _ => constant _
      | exact quietBind (count _ (fun _ => ⟨rfl,rfl,rfl⟩)) fun _ => quietBind (right _) fun _ => constant _
  case sum a b left right =>
    refine quietBind (left _) fun _ => quietBind (check _) fun _ => quietFold ?_ _ _
    exact fun _ _ => quietBind (right _) (fun _ => constant _)
  case maximum a b c size body empty =>
    apply quietBind (size _)
    intro n
    apply quietBind (check _)
    intro _
    cases n.toNat
    · exact empty _
    · refine quietBind (count _ (fun _ => ⟨rfl,rfl,rfl⟩)) fun _ =>
        quietBind (body _) fun _ => quietFold ?_ _ _
      exact fun _ _ => quietBind (body _) (fun _ => constant _)
  case ceilDiv a b left right =>
    exact quietBind (left _) fun _ => quietBind (right _) fun _ =>
      quietBind (check _) fun _ => constant _

theorem choices (p : Program) (f : Frame) (slot : Nat) (size test score : Term) :
    Quiet (menu p f slot size test score) := by
  unfold menu value
  apply quietBind (expression _ _ _ _ _)
  intro n
  apply quietBind (check _)
  intro _
  apply quietFold
  intro m i
  apply quietBind
  · unfold StackMachine.put
    exact quietBind (check _) fun _ => constant _
  intro locals
  apply quietBind (expression _ _ _ _ _)
  intro x
  by_cases h : (x == 0) = true
  · simp only [if_pos h]
    exact constant _
  simp only [if_neg h]
  apply quietBind (constant _)
  intro _
  apply quietBind (expression _ _ _ _ _)
  intro y
  cases m.best
  · exact quietBind (constant _) fun _ => constant _
  · exact quietBind (count _ (fun _ => ⟨rfl,rfl,rfl⟩)) fun _ =>
      quietBind (constant _) fun _ => constant _

end ORProof.Meter
run_cmd ORProof.audit `ORProof.Meter.quietBind
run_cmd ORProof.audit `ORProof.Meter.quietFold
run_cmd ORProof.audit `ORProof.Meter.read
run_cmd ORProof.audit `ORProof.Meter.expression
run_cmd ORProof.audit `ORProof.Meter.choices
