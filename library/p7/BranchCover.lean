/- A leaf supplies a lower bound or excludes its entire region (none).
   This rule composes such premises. It does not certify the individual leaves. -/
namespace BranchCover

abbrev Path := List (Nat × Bool)
abbrev Bound := Option Nat

inductive Tree where
  | leaf (path : Path) (bound : Bound)
  | split (index : Nat) (closed opened : Tree)

def agrees (a : Nat → Bool) : Path → Prop
  | [] => True
  | (i,b) :: rest => a i = b ∧ agrees a rest

def permits : Bound → Nat → Prop
  | none, _ => False
  | some lo, cost => lo ≤ cost

def merge : Bound → Bound → Bound
  | none, r => r
  | l, none => l
  | some l, some r => some (min l r)

theorem left {l r : Bound} {z : Nat} (h : permits l z) : permits (merge l r) z := by
  cases l <;> cases r <;> simp [permits, merge] at h ⊢ <;> omega

theorem right {l r : Bound} {z : Nat} (h : permits r z) : permits (merge l r) z := by
  cases l <;> cases r <;> simp [permits, merge] at h ⊢ <;> omega

namespace Tree

def aligned : Tree → Path → Bool
  | .leaf actual _, p => decide (actual = p)
  | .split i l r, p => l.aligned ((i,false) :: p) && r.aligned ((i,true) :: p)

def result : Tree → Bound
  | .leaf _ b => b
  | .split _ l r => merge l.result r.result

def evidence (a : Nat → Bool) (z : Nat) : Tree → Prop
  | .leaf path b => agrees a path → permits b z
  | .split _ l r => evidence a z l ∧ evidence a z r

theorem combine (t : Tree) (p : Path) (h : t.aligned p = true)
    (a : Nat → Bool) (z : Nat) (path : agrees a p) (facts : evidence a z t) :
    permits t.result z := by
  induction t generalizing p with
  | leaf actual b =>
    simp [aligned] at h
    subst actual
    exact facts path
  | split i l r ihl ihr =>
    simp only [aligned, Bool.and_eq_true] at h
    cases choice : a i with
    | false => exact left (r := r.result) (ihl _ h.1 ⟨choice, path⟩ facts.1)
    | true => exact right (l := l.result) (ihr _ h.2 ⟨choice, path⟩ facts.2)

def Claim (t : Tree) (b : Bound) : Prop :=
  t.aligned [] = true ∧ t.result = b ∧
  ∀ a z, evidence a z t → permits b z

theorem certify (t : Tree) (b : Bound) (h : t.aligned [] = true)
    (eq : t.result = b) : Claim t b := by
  subst b
  exact ⟨h, rfl, fun a z facts => combine t [] h a z trivial facts⟩

end Tree
end BranchCover
