import ORProof.Semantics

/- A subsystem keeps the original box. An empty row group is the empty
   conjunction for this diagnostic only. It does not form a new valid task. -/
namespace ORProof.Conflict
open ORProof.Semantics

abbrev Key := String × String
abbrev Entry := Key × Point

def labels (t : Task) : List Key :=
  t.scenarios.flatMap fun s => s.rows.map fun r => (s.name, r.rule)

def selected (t : Task) (ks : List Key) : Task :=
  { t with scenarios := t.scenarios.map fun s =>
      { s with rows := s.rows.filter fun r => decide ((s.name, r.rule) ∈ ks) } }

def exceptKey (ks : List Key) (k : Key) := ks.filter fun x => decide (x ≠ k)

theorem downward (t : Task) (p : Point) (a b : List Key)
    (sub : ∀ k ∈ a, k ∈ b) (h : safe (selected t b) p = true) :
    safe (selected t a) p = true := by
  simp only [safe, selected, List.all_eq_true, List.mem_map, accepts, List.mem_filter,
    decide_eq_true_eq] at h ⊢
  rintro _ ⟨s, hs, rfl⟩ r hr
  obtain ⟨mem, hk⟩ := List.mem_filter.mp hr
  apply h _ ⟨s, hs, rfl⟩ r
  exact List.mem_filter.mpr ⟨mem, decide_eq_true (sub _ (of_decide_eq_true hk))⟩

def Irreducible (t : Task) (es : List Entry) : Prop :=
  let ks := es.map Prod.fst
  valid t = true ∧ ks.Nodup ∧ (∀ k ∈ ks, k ∈ labels t) ∧
  (∀ p, inside t.variables p → safe (selected t ks) p ≠ true) ∧
  (∀ e ∈ es, inside t.variables e.2 ∧ safe (selected t (exceptKey ks e.1)) e.2 = true) ∧
  (∀ a : List Key, (∀ k ∈ a, k ∈ ks) → (∃ k ∈ ks, k ∉ a) →
    ∃ p, inside t.variables p ∧ safe (selected t a) p = true)

theorem check (t : Task) (es : List Entry) (v : valid t = true)
    (distinct : (es.map Prod.fst).Nodup)
    (known : (es.map Prod.fst).all (fun k => decide (k ∈ labels t)) = true)
    (blocked : (box t.variables).all (fun p => !safe (selected t (es.map Prod.fst)) p) = true)
    (deletions : es.all (fun e => decide (e.2 ∈ box t.variables) &&
       safe (selected t (exceptKey (es.map Prod.fst) e.1)) e.2) = true) :
    Irreducible t es := by
  have works : ∀ e ∈ es, inside t.variables e.2 ∧
      safe (selected t (exceptKey (es.map Prod.fst) e.1)) e.2 = true := by
    intro e he
    have w := Bool.and_eq_true_iff.mp (List.all_eq_true.mp deletions e he)
    exact ⟨(coverage _ _).mp (of_decide_eq_true w.1), w.2⟩
  refine ⟨v, distinct, ?_, ?_, works, ?_⟩
  · exact fun k hk => of_decide_eq_true (List.all_eq_true.mp known k hk)
  · intro p hp ok
    have bad := List.all_eq_true.mp blocked p ((coverage _ _).mpr hp)
    simp [ok] at bad
  · rintro a sub ⟨k, hk, absent⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
    refine ⟨e.2, (works e he).1, downward _ _ _ _ ?_ (works e he).2⟩
    intro key mem
    exact List.mem_filter.mpr ⟨sub key mem, decide_eq_true (fun eq => absent (eq ▸ mem))⟩

end ORProof.Conflict
