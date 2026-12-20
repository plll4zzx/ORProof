import Std

namespace ORProof.SourceWitness
universe u

def identifier (s : String) : Bool :=
  match s.data with
  | [] => false
  | h :: t => (h.isAlpha || h == '_') && t.all (fun c => c.isAlphanum || c == '_')

/-- Blank and full-line comment trivia only. Reject ambiguous line boundaries. -/
def lines (source : String) : List String :=
  let rows := source.data.foldr (fun c (rest : List (List Char)) =>
    if c == '\n' then [] :: rest else
      match rest with
      | [] => [[c]]
      | x :: xs => (c :: x) :: xs) [[]]
  (rows.filter (fun s => match s with
    | [] => false
    | '#' :: _ => false
    | _ => true)).map String.mk

/-- Only LF and printable ASCII are admitted in this canonical dialect.
    This excludes alternative line separators hidden in a comment. -/
def clean (source : String) : Bool :=
  source.data.all (fun c => c == '\n' || (32 ≤ c.toNat && c.toNat ≤ 126))

/-- A library fixes the derivations, the binding rules and both interpretations.
    A caller proposes names but cannot remove a conflicting derivation. -/
structure Grammar (B : Type) (T : Type u) (M : Type) where
  library : List T
  valid : B → Bool
  spell : B → T → List String
  meaning : T → M

namespace Grammar
variable {B : Type} {T : Type u} {M : Type} (g : Grammar B T M) (source : String) (b : B)

def Reads (t : T) : Prop :=
  clean source = true ∧ g.valid b = true ∧ lines source = g.spell b t

open Classical in
noncomputable def candidates : List T :=
  g.library.filter (fun t => decide (g.Reads source b t))

theorem candidate {t : T} :
    t ∈ g.candidates source b ↔ t ∈ g.library ∧ g.Reads source b t := by
  simp [candidates]

noncomputable def decode : Option M :=
  match g.candidates source b with
  | [t] => some (g.meaning t)
  | _ => none

theorem unique {m : M} (ok : g.decode source b = some m) :
    ∃ t, t ∈ g.library ∧ g.Reads source b t ∧ g.meaning t = m ∧
      ∀ u, u ∈ g.library → g.Reads source b u → u = t := by
  unfold decode at ok
  split at ok
  · rename_i t eq
    have h := (g.candidate source b (t := t)).mp (by simp [eq])
    refine ⟨t, h.1, h.2, Option.some.inj ok, ?_⟩
    intro u hu read
    have mem := (g.candidate source b).mpr ⟨hu, read⟩
    simpa [eq] using mem
  · contradiction

theorem ambiguous {t u : T} (ht : t ∈ g.library) (hu : u ∈ g.library)
    (rt : g.Reads source b t) (ru : g.Reads source b u) (ne : t ≠ u) :
    g.decode source b = none := by
  cases eq : g.decode source b with
  | none => rfl
  | some m =>
    obtain ⟨_, _, _, _, only⟩ := g.unique source b eq
    exact False.elim (ne ((only t ht rt).trans (only u hu ru).symm))

theorem singleton {t : T} (one : g.library = [t]) (read : g.Reads source b t) :
    g.decode source b = some (g.meaning t) := by
  simp [decode, candidates, one, read]

theorem missing (no : ∀ t, t ∈ g.library → ¬ g.Reads source b t) :
    g.decode source b = none := by
  cases eq : g.decode source b with
  | none => rfl
  | some m =>
    obtain ⟨t, h, r, _⟩ := g.unique source b eq
    exact False.elim (no t h r)

end Grammar
end ORProof.SourceWitness
