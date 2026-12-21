import ORProof.Keyed

namespace ORProof.Keyed
open ORProof.Semantics (Point inside)

/-- A membership test may return false. A read requires the particular key or slot. -/
def Readable (env : Context) (op name : String) (i : Number) : Prop :=
  (i.den = 1 ∧ 0 ≤ i.num) ∧ ((op = "get" ∧ ∃ xs v, env.lookup name = some (.table xs) ∧ xs.lookup i.num.toNat = some v) ∨
    (op = "has" ∧ ∃ xs, env.lookup name = some (.table xs)) ∨
    (op = "at" ∧ ∃ xs, env.lookup name = some (.vector xs) ∧ i.num.toNat < xs.length))

def Stops (op : String) (x : Number) : Prop :=
  (op = "and" ∧ x = 0) ∨ (op = "or" ∧ x = 1)

/-- A decisive element discharges the suffix, never an earlier element. -/
def PrefixDomain (op : String) (safe : Nat → Prop) (value : Nat → Option Number) : List Nat → Prop
  | [] => True
  | k :: rest => safe k ∧ ∃ x, value k = some x ∧
      (Stops op x ∨ PrefixDomain op safe value rest)

def Domain (axes : Axes) (env : Context) (locals : List (String × Nat)) : Expr → Prop
  | .lit _ => True
  | .ref name => (∃ k, locals.lookup name = some k) ∨ (∃ v, env.lookup name = some (.scalar v))
  | .read op name key => Domain axes env locals key ∧
      ∃ i, eval axes env locals key = some i ∧ Readable env op name i
  | .binary op a b => Domain axes env locals a ∧ ∃ x, eval axes env locals a = some x ∧
      (Stops op x ∨ (Domain axes env locals b ∧ ∃ y, eval axes env locals b = some y ∧
        (op = "ceil_div" → x.den = 1 ∧ y.den = 1 ∧ 0 ≤ x.num ∧ 0 < y.num)))
  | .fold op name axis body => ∃ ks bin init, axes.lookup axis = some ks ∧
      foldRule op = some (bin,init) ∧
      PrefixDomain bin (fun k => Domain axes env ((name,k)::locals) body)
        (fun k => eval axes env ((name,k)::locals) body) ks

private theorem operands {op : String} {a b : Option Number} {v : Number}
    (h : applyOp op a b = some v) :
    ∃ x, a = some x ∧ (Stops op x ∨ ∃ y, b = some y ∧ (op = "ceil_div" → x.den = 1 ∧ y.den = 1 ∧ 0 ≤ x.num ∧ 0 < y.num)) := by
  cases a with
  | none => simp [applyOp] at h
  | some x =>
    refine ⟨x,rfl,?_⟩
    by_cases close : Stops op x
    · exact Or.inl close
    have ha : ¬(op = "and" ∧ x = 0) := fun hx => close (.inl hx)
    have ho : ¬(op = "or" ∧ x = 1) := fun hx => close (.inr hx)
    cases b with
    | none => simp [applyOp, ha, ho] at h
    | some y =>
      refine Or.inr ⟨y,rfl,?_⟩
      rintro rfl
      simp [applyOp] at h
      exact h.1

private theorem foldDomain {op : String} {safe : Nat → Prop} {value : Nat → Option Number}
    (body : ∀ k x, value k = some x → safe k) {ks : List Nat} {init v : Number}
    (h : ks.foldr (fun k rest => applyOp op (value k) rest) (some init) = some v) :
    PrefixDomain op safe value ks := by
  induction ks generalizing v with
  | nil => trivial
  | cons k ks ih =>
    rw [List.foldr_cons] at h
    obtain ⟨x,hx,more⟩ := operands h
    refine ⟨body k x hx, x, hx, ?_⟩
    rcases more with stop | ⟨y,hy,_⟩
    · exact .inl stop
    · exact .inr (ih hy)

theorem evalDomain {axes : Axes} {env : Context} {locals : List (String × Nat)} {e : Expr} {v : Number}
    (h : eval axes env locals e = some v) : Domain axes env locals e := by
  induction e generalizing locals v with
  | lit => trivial
  | ref name =>
    rw [eval] at h
    cases hl : locals.lookup name with
    | some k => exact .inl ⟨k,hl⟩
    | none =>
      cases he : env.lookup name with
      | none => simp [hl, he] at h
      | some val =>
        cases val with
        | scalar x => exact .inr ⟨x,he⟩
        | _ => simp [hl, he] at h
  | read op name key ih =>
    rw [eval] at h
    cases hk : eval axes env locals key <;> simp [hk] at h
    rename_i i
    cases he : env.lookup name <;> simp [he] at h
    rename_i val
    by_cases nonneg : i.den = 1 ∧ 0 ≤ i.num
    case neg => simp [guard, failure, nonneg] at h
    simp [guard, nonneg] at h
    refine ⟨ih hk, i, hk, nonneg, ?_⟩
    cases val with
    | scalar => contradiction
    | vector xs =>
      simp only [access] at h
      split at h
      · exact .inr (.inr ⟨by assumption, xs, he, (List.getElem?_eq_some_iff.mp h).choose⟩)
      · contradiction
    | table xs =>
      simp only [access] at h
      split at h
      · exact .inl ⟨by assumption, xs, v, he, h⟩
      · split at h
        · exact .inr (.inl ⟨by assumption, xs, he⟩)
        · contradiction
  | binary op a b ha hb =>
    rw [eval] at h
    obtain ⟨x,hx,more⟩ := operands h
    refine ⟨ha hx, x, hx, ?_⟩
    rcases more with stop | ⟨y,hy,guard⟩
    · exact .inl stop
    · exact .inr ⟨hb hy,y,hy,guard⟩
  | fold op name axis body ih =>
    rw [eval] at h
    cases hk : axes.lookup axis <;> simp [hk] at h
    cases hr : foldRule op <;> simp [hr] at h
    exact ⟨_,_,_,hk,hr,foldDomain (fun _ _ hv => ih hv) h⟩

private theorem eachDomain {axes : Axes} {env : Context} {xs : List Expr} {ys : List Number}
    (h : xs.mapM (eval axes env []) = some ys) : ∀ e ∈ xs, Domain axes env [] e := by
  induction xs generalizing ys with
  | nil => simp
  | cons e es ih =>
    rw [List.mapM_cons] at h
    cases he : eval axes env [] e <;> simp [he] at h
    cases hs : es.mapM (eval axes env []) <;> simp [hs] at h
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact evalDomain he
    · exact ih hs t ht

/-- No feasibility premise. A failed row cannot hide a bad objective or a later row. -/
def ModelDomain (dense : Bool) (s : Model) (p : Point) : Prop :=
  (∀ t ∈ s.assumptions, Domain s.axes s.inputs [] t) ∧
    ∃ bindings, bindPoint dense s.choices p = some bindings ∧
      (∀ t ∈ s.constraints, Domain s.axes (bindings ++ s.inputs) [] t) ∧
      Domain s.axes (bindings ++ s.inputs) [] s.objective

theorem observeDomain {dense : Bool} {s : Model} {p : Point} {result : List Number × Number}
    (h : observe dense s p = some result) : ModelDomain dense s p := by
  unfold observe at h
  cases ha : s.assumptions.mapM (eval s.axes s.inputs []) <;> simp [ha] at h
  rename_i tests
  simp [guard, failure] at h
  split at h
  case isFalse => contradiction
  cases hb : bindPoint dense s.choices p <;> simp [hb] at h
  rename_i bindings
  cases hc : s.constraints.mapM (eval s.axes (bindings ++ s.inputs) []) <;> simp [hc] at h
  cases ho : eval s.axes (bindings ++ s.inputs) [] s.objective <;> simp [ho] at h
  exact ⟨eachDomain ha, bindings, hb, eachDomain hc, evalDomain ho⟩

theorem bothDomains {src ir : Model} (h : agrees src ir = true) (p : Point) (hp : inside (vars src) p) :
    ModelDomain false src p ∧ ModelDomain true ir p := by
  obtain ⟨_, _, _, _, a, b⟩ := preserves h p hp
  exact ⟨observeDomain a, observeDomain b⟩

end ORProof.Keyed
