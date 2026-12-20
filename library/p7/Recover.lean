/- Compose the generated coordinate machine with the original graph model.
   The two input types have different domains and distinct monetary and coordinate scales. -/
namespace Recover
open ORProof.Indexed ORProof.Loop

theorem weaken {S A R : Type} (m : Machine S A R) {P Q : R → Prop}
    (lift : ∀ x, P x → Q x) {k : Nat} {s : S} (exec : Within m P k s) :
    Within m Q k s := by
  induction k generalizing s with
  | zero => exact False.elim exec
  | succ k ih =>
    refine ⟨exec.1, ?_, fun stop => lift _ (exec.2.2 stop)⟩
    intro active
    obtain ⟨enabled, step⟩ := exec.2.1 active
    exact ⟨enabled, fun a ok => ih (step a ok)⟩

variable (p : Original.VectorGoal.Inputs) (q : Vec) (d : Nat)
abbrev num (v : Vec) : Original.Weighted.QVec := fun i => v i
def input : VectorGoal.Inputs := ⟨d, p.i1, q⟩

theorem domain (hx : Original.Half.relaxed p (num q) d) :
    VectorGoal.validInput (input p q d) := by
  change 0 < d ∧ ∀ i, i < p.i1 → q i ≤ d
  refine ⟨by have := hx.1; omega, ?_⟩
  intro i hi
  exact Int.ofNat_le.mp (hx.2.1 i hi).2

theorem safe (h : Original.VectorGoal.validInput p) : Original.VectorGoal.dataSafe p := by
  refine ⟨trivial, fun _ => ⟨?_, ?_⟩⟩
  · intro e he
    obtain ⟨l,r⟩ := Original.Weighted.endpoints p h he
    exact Nat.lt_trans l r
  · intro e he
    exact (Original.Weighted.endpoints p h he).2

theorem transfer (h : Original.VectorGoal.validInput p) (x : Vec)
    (result : VectorGoal.post (input p q d) x)
    (ok : Original.VectorGoal.feasible p (Original.Half.cut (num q) d)) :
    Original.VectorGoal.feasible p x ∧
    Original.VectorGoal.cost p x = Original.VectorGoal.cost p (Original.Half.cut (num q) d) := by
  have same : ∀ i, i < p.i1 → x i = Original.Half.cut (num q) d i := by
    intro i hi
    rw [Coordinates.unique (input p q d) x result.1 hi]
    change (if d ≤ 2 * q i then 1 else 0) =
      (if (d : Int) ≤ 2 * (q i : Int) then 1 else 0)
    split <;> split <;> omega
  refine ⟨⟨result.1.1, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨l,r⟩ := Original.Weighted.endpoints p h he
    rw [same _ (Nat.lt_trans l r), same _ r]
    exact ok.2 e he
  · unfold Original.VectorGoal.cost
    apply Original.Weighted.congrI
    intro i hi
    rw [same i hi]

def runs (goal : Vec → Prop) :=
  Within (VectorGoal.machine (input p q d)) goal (p.i1 + 1)
    (VectorGoal.initial (input p q d))

theorem execute (hx : Original.Half.relaxed p (num q) d) :
    runs p q d (VectorGoal.post (input p q d)) := by
  have result := (checkedVector _ (domain p q d hx)).2
  have fuel : VectorGoal.rank (input p q d) (VectorGoal.initial (input p q d)) = p.i1 := by
    change ((p.i1 : Int) - ↑(sumN p.i1 (fun _ => 0))).toNat = p.i1
    rw [sumZero]
    omega
  rw [fuel] at result
  exact result

theorem fractional (h : Original.VectorGoal.validInput p)
    (hx : Original.Half.relaxed p (num q) d) :
    runs p q d (fun x => Original.VectorGoal.feasible p x ∧
      Original.VectorGoal.cost p x * d ≤ Original.Weighted.value p (num q) * 2) := by
  apply weaken _ _ (execute p q d hx)
  intro x result
  obtain ⟨ok, high⟩ := Original.Half.rounded p h _ _ hx
  obtain ⟨feas, cost⟩ := transfer p q d h x result ok
  exact ⟨feas, by rw [cost]; exact high⟩

theorem certified (z : Original.Weighted.QVec) (h : Original.VectorGoal.validInput p)
    (hx : Original.Half.relaxed p (num q) d) (hz : Original.Weighted.dual p z)
    (eq : Original.Weighted.value p (num q) = Original.VectorGoal.sumI p.i0 z * d) :
    Original.VectorGoal.dataSafe p ∧
    VectorGoal.dataSafe (input p q d) ∧ runs p q d (Original.VectorGoal.post p) := by
  refine ⟨safe p h, (checkedVector _ (domain p q d hx)).1, ?_⟩
  apply weaken _ _ (execute p q d hx)
  intro x result
  obtain ⟨ok, high⟩ := Original.Half.certified p h _ z _ hx hz eq
  obtain ⟨feas, cost⟩ := transfer p q d h x result ok
  refine ⟨feas, fun y hy => ?_⟩
  rw [cost]
  exact high y hy

theorem observed (h : Original.VectorGoal.validInput p) (x : Vec)
    (result : VectorGoal.feasible (input p q d) x)
    (hx : Original.Half.relaxed p (num q) d) :
    Original.VectorGoal.feasible p x ∧
    Original.VectorGoal.cost p x * d ≤ Original.Weighted.value p (num q) * 2 ∧
    (∀ z, Original.Weighted.dual p z →
      Original.Weighted.value p (num q) = Original.VectorGoal.sumI p.i0 z * d →
      Original.VectorGoal.post p x) := by
  have out := Coordinates.optimal _ x (fun i hi => Coordinates.unique _ x result hi)
  obtain ⟨ok, high⟩ := Original.Half.rounded p h _ _ hx
  obtain ⟨feas, cost⟩ := transfer p q d h x out ok
  refine ⟨feas, by rw [cost]; exact high, ?_⟩
  intro z hz eq
  refine ⟨feas, fun y hy => ?_⟩
  rw [cost]
  exact (Original.Half.certified p h _ z _ hx hz eq).2 y hy

end Recover
