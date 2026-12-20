import Std

/- Deterministic semantics for structured, pure blocks. None covers failed checks,
   undefined accesses, and a non-decreasing or negative loop rank. -/
namespace ORProof.Structured

noncomputable section
open Classical
variable {S : Type}

abbrev Code (S : Type) := S → Option S

def step (ok : S → Prop) (write : S → S) : Code S :=
  fun s => if ok s then some (write s) else none

def seq (a b : Code S) : Code S := fun s => (a s).bind b

def branch (ok test : S → Prop) (yes no : Code S) : Code S :=
  fun s => if ok s then (if test s then yes else no) s else none

def visit (ok test : S → Prop) (rank : S → Int) (body : Code S) : Nat → Code S
  | 0 => fun _ => none
  | fuel+1 => fun s =>
    if ok s ∧ 0 ≤ rank s then
      if test s then
        (body s).bind fun t =>
          if rank t < rank s then visit ok test rank body fuel t else none
      else some s
    else none

def loop (ok test : S → Prop) (rank : S → Int) (body : Code S) : Code S :=
  fun s => visit ok test rank body ((rank s).toNat + 1) s

/-- Totality includes the final guard evaluation, even for an empty loop. -/
theorem total {ok test : S → Prop} {rank : S → Int} {body : Code S}
    (inv : S → Prop)
    (valid : ∀ s, inv s → ok s ∧ 0 ≤ rank s)
    (advance : ∀ s, inv s → test s → ∃ t, body s = some t ∧ inv t ∧ rank t < rank s)
    (s : S) (init : inv s) :
    ∃ t, loop ok test rank body s = some t ∧ inv t ∧ ¬test t := by
  suffices ∀ fuel x, inv x → (rank x).toNat < fuel →
      ∃ t, visit ok test rank body fuel x = some t ∧ inv t ∧ ¬test t from
    this _ s init (Nat.lt_succ_self _)
  intro fuel
  induction fuel with
  | zero => intros; omega
  | succ k ih =>
    intro x hx bound
    have h := valid x hx
    simp only [visit, if_pos h]
    by_cases cond : test x
    · obtain ⟨y, hy, iy, lt⟩ := advance x hx cond
      have yn := (valid y iy).2
      obtain ⟨z, hz, iz, done⟩ := ih y iy (by omega)
      exact ⟨z, by simp only [if_pos cond, hy, Option.some_bind, if_pos lt, hz], iz, done⟩
    · exact ⟨x, by rw [if_neg cond], hx, cond⟩

end
end ORProof.Structured
