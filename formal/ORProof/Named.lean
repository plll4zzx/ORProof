import ORProof.VectorTask

/- Named fold variables are read from a left-biased environment. The compiled
   expression instead reads a stack of values by position. -/
namespace ORProof.VectorTask
open ORProof.Semantics

inductive Named where
  | lit (x : Int)
  | var (name : String)
  | get (name : String) (index : Named)
  | binary (op : {v : String // v ≠ "at"}) (lhs rhs : Named)
  | fold (op name : String) (count body fallback : Named)

namespace Named
abbrev Env := List (String × Int)

def ref (names : List String) (x : String) : Tree :=
  if x ∈ names then .localIdx (names.idxOf x) else .global x

def resolve (names : List String) : Named → Tree
  | .lit x => .lit x
  | .var x => ref names x
  | .get x i => .binary "at" (ref names x) (resolve names i)
  | .binary op a b =>
    .binary op.val (resolve names a) (resolve names b)
  | .fold op x n f d => .fold op (resolve names n) (resolve (x :: names) f) (resolve names d)

/-- The scalar primitive itself is shared with the target language. No binder
    or variable is present in either operand of this primitive call. -/
def primitive (s : Model) (op : String) (a b : Int) :=
  eval s [] [] (.binary op (.lit a) (.lit b))

def meaning (s : Model) (p : Point) (ρ : Env) : Named → Option Int
  | .lit i => some i
  | .var x => do
    if let some v := ρ.lookup x then return v
    let [v] ← lookup s p x | none
    return v
  | .get x i => do
    if (ρ.lookup x).isSome then none else
    let j ← meaning s p ρ i
    if j < 0 then none else (← lookup s p x)[j.toNat]?
  | .binary op a b => do
    let x ← meaning s p ρ a
    if op.val == "and" && x == 0 then return 0
    if op.val == "or" && x == 1 then return 1
    primitive s op.val x (← meaning s p ρ b)
  | .fold op x n f d => do
    let k ← meaning s p ρ n
    guard (k ≥ 0)
    let vs ← (List.range k.toNat).mapM fun i => meaning s p ((x,Int.ofNat i)::ρ) f
    if op == "sum" then return vs.sum
    match vs with
    | [] => meaning s p ρ d
    | h :: t => some (t.foldl max h)

theorem slot (ρ : Env) (x : String) :
    ρ.lookup x = if x ∈ ρ.map Prod.fst then
      (ρ.map Prod.snd)[(ρ.map Prod.fst).idxOf x]? else none := by
  induction ρ with
  | nil => simp
  | cons pair rest ih =>
    obtain ⟨y,v⟩ := pair
    by_cases eq : y = x
    · subst y; simp
    · simp only [List.lookup_cons, List.map_cons, List.idxOf_cons, List.mem_cons]
      have h₁ : (x == y) = false := beq_eq_false_iff_ne.mpr (Ne.symm eq)
      have h₂ : (y == x) = false := beq_eq_false_iff_ne.mpr eq
      simp only [h₁, h₂, Bool.cond_false, List.getElem?_cons_succ, ih, Ne.symm eq, false_or]

private theorem present (ρ : Env) (x : String) (h : x ∈ ρ.map Prod.fst) :
    ∃ v, ρ.lookup x = some v := by
  induction ρ with
  | nil => simp at h
  | cons pair rest ih =>
    obtain ⟨y,v⟩ := pair
    by_cases eq : x = y
    · subst y; simp
    · have h₁ : (x == y) = false := beq_eq_false_iff_ne.mpr eq
      simp only [List.lookup_cons, h₁]
      exact ih (by simpa only [List.map_cons, List.mem_cons, eq, false_or] using h)

theorem correct (s : Model) (p : Point) (ρ : Env) (t : Named) :
    eval s p (ρ.map Prod.snd) (resolve (ρ.map Prod.fst) t) = meaning s p ρ t := by
  induction t generalizing ρ with
  | lit => rfl
  | var x =>
    by_cases h : x ∈ ρ.map Prod.fst
    · obtain ⟨v,hv⟩ := present ρ x h
      have hi := slot ρ x
      rw [hv, if_pos h] at hi
      simp [resolve, ref, h, eval, meaning, hv, ← hi]
    · have hv := slot ρ x
      rw [if_neg h] at hv
      simp [resolve, ref, h, eval, meaning, hv]
      cases lookup s p x with
      | none => rfl
      | some xs => cases xs with
        | nil => rfl
        | cons a l => cases l <;> rfl
  | get x i ih =>
    by_cases h : x ∈ ρ.map Prod.fst
    · obtain ⟨v,hv⟩ := present ρ x h
      simp [resolve, ref, h, eval, meaning, hv]
    · have hv := slot ρ x
      rw [if_neg h] at hv
      simp [resolve, ref, h, eval, meaning, hv, ih]
  | binary op a b ha hb =>
    obtain ⟨op,atOp⟩ := op
    simp [resolve, atOp, eval, meaning, ha, hb]
    cases meaning s p ρ a with
    | none => simp
    | some x =>
      by_cases stop : op = "and" ∧ x = 0
      · simp [stop]
      by_cases skip : op = "or" ∧ x = 1
      · simp [skip]
      cases meaning s p ρ b <;> simp [primitive, eval, atOp, stop, skip]
  | fold op x n f d hn hf hd =>
    have body (i : Nat) := hf ((x, Int.ofNat i) :: ρ)
    simp only [List.map_cons] at body
    rw [resolve, eval, meaning, hn, hd]
    simp only [body]
    rfl

structure Spec where
  assumptions : List Named
  constraints : List Named
  objective : Named
  bound : Option Named

def Matches (s : Model) (a : Spec) : Prop :=
  s.assumptions = a.assumptions.map (resolve []) ∧
  s.constraints = a.constraints.map (resolve []) ∧
  s.objective = resolve [] a.objective ∧
  s.bound = a.bound.map (resolve [])

def check (s : Model) (a : Spec) (p : Point) : Option (Bool × Int) := do
  let guards ← a.assumptions.mapM (meaning s p [])
  guard (guards.all (· == 1))
  let flags ← a.constraints.mapM (meaning s p [])
  return (flags.all (· == 1), ← meaning s p [] a.objective)

def benchmark (s : Model) (a : Spec) (opt : Int) : Option Int :=
  match a.bound with
  | none => some opt
  | some t => meaning s [] [] t

private theorem closed (s : Model) (p : Point) (t : Named) :
    eval s p [] (resolve [] t) = meaning s p [] t := correct s p [] t

private theorem checks (s : Model) (p : Point) (ts : List Named) :
    (ts.map (resolve [])).mapM (eval s p []) = ts.mapM (meaning s p []) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [List.map_cons, List.mapM_cons, List.mapM_cons, closed, ih]

theorem preserve {s : Model} {a : Spec} (h : Matches s a) (p : Point) :
    evaluate s p = check s a p := by
  obtain ⟨ha,hc,ho,_⟩ := h
  unfold evaluate check
  rw [ha,hc,ho,checks,checks,closed]

theorem preserveBound {s : Model} {a : Spec} (h : Matches s a) (opt : Int) :
    lowerOrUpper s opt = benchmark s a opt := by
  unfold lowerOrUpper benchmark
  rw [h.2.2.2]
  cases a.bound with
  | none => rfl
  | some t => exact closed s [] t

end Named
end ORProof.VectorTask
