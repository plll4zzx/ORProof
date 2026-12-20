/- Submitted against the generated coordinate task, independent of any graph. -/
open ORProof.Indexed VectorGoal
namespace Coordinates

variable (p : Inputs)

def bit (i : Nat) : Nat := if p.i0 ≤ 2 * p.i2 i then 1 else 0

theorem unique (x : Vec) (h : feasible p x) {i : Nat} (hi : i < p.i1) :
    x i = bit p i := by
  have a := h.1 i hi
  have b := h.2.1 i hi
  have c := h.2.2 i hi
  unfold bit
  split <;> omega

theorem optimal (x : Vec) (hx : ∀ i, i < p.i1 → x i = bit p i) : post p x := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    rw [hx i hi]
    unfold bit
    split <;> omega
  · intro i hi
    rw [hx i hi]
    unfold bit
    split <;> omega
  · intro i hi
    rw [hx i hi]
    unfold bit
    split <;> omega
  · intro y hy
    have eq : sumN p.i1 x = sumN p.i1 y :=
      sumCongr (fun i hi => (hx i hi).trans (unique p y hy hi).symm)
    change 1 * sumN p.i1 x ≤ 1 * sumN p.i1 y
    rw [eq]
    exact Nat.le_refl _

def Inv (s : State) : Prop := ∀ i, i < p.i1 →
  (s.v1 i = 0 ∧ s.v0 i = 0) ∨ (s.v1 i = 1 ∧ s.v0 i = bit p i)

theorem count {n : Nat} (f : Vec) (h : ∀ i, i < n → f i ≤ 1) : sumN n f ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have a := ih (fun i hi => h i (by omega))
    have b := h n (by omega)
    rw [sumN]
    omega

theorem bounded (s : State) (h : Inv p s) : sumN p.i1 s.v1 ≤ p.i1 :=
  count s.v1 (fun i hi => by have := h i hi; omega)

theorem keep (s : State) (a : Nat) (hs : Inv p s) (ok : (machine p).allowed s a) :
    Inv p ((machine p).step s a) := by
  intro i hi
  have old : s.v1 a = 0 := ok.2
  have zero : s.v0 a = 0 := by have := hs a ok.1; omega
  by_cases eq : i = a
  · subst i
    right
    by_cases test : p.i0 ≤ 2 * p.i2 a <;> simp [machine, put, test, bit, zero]
  · by_cases test : p.i0 ≤ 2 * p.i2 a <;>
      simpa [machine, test, put, eq] using hs i hi

theorem grows (s : State) (a : Nat) (ok : (machine p).allowed s a) :
    sumN p.i1 ((machine p).step s a).v1 = sumN p.i1 s.v1 + 1 := by
  have old : s.v1 a = 0 := ok.2
  have eq : put s.v1 a 1 = (fun j => s.v1 j + (if j = a then 1 else 0)) := by
    funext j
    by_cases h : j = a <;> simp [put, h, old]
  change sumN p.i1 (put s.v1 a 1) = _
  rw [eq, sumAdd, sumOne _ _ ok.1]

end Coordinates

open Coordinates

def vectorEvidence (p : Inputs) (_ : validInput p) : Evidence p := by
  refine ⟨⟨trivial, fun _ => trivial⟩, Inv p, fun _ _ => Or.inl ⟨rfl, rfl⟩, ?_⟩
  constructor
  · intro s hs
    have high := bounded p s hs
    refine ⟨high, ?_, fun _ _ => trivial⟩
    change 0 ≤ (p.i1 : Int) - ↑(sumN p.i1 s.v1)
    omega
  · intro s _ guard
    obtain ⟨i,hi,low⟩ := guard
    exact ⟨i,hi,by omega⟩
  · exact fun s a hs _ ok => keep p s a hs ok
  · intro s a hs _ ok
    have inc := grows p s a ok
    have high := bounded p _ (keep p s a hs ok)
    change ((p.i1 : Int) - ↑(sumN p.i1 ((machine p).step s a).v1)).toNat <
      ((p.i1 : Int) - ↑(sumN p.i1 s.v1)).toNat
    omega
  · intro s hs stop
    apply optimal
    intro i hi
    rcases hs i hi with h | h
    · exact False.elim (stop ⟨i, hi, by have := h.1; omega⟩)
    · exact h.2
