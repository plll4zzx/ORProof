import ORProof.Head
import ORProof.TableCorrect

namespace ORProof.TableCut
open Indexed Structured Knapsack TableLoop TableProgram
noncomputable section
local infixr:60 " ;;ₛ " => ORProof.Structured.seq
set_option maxHeartbeats 1500000

def prepare (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  pc0 n W w v ;;ₛ pc1 n W w v ;;ₛ pc2 n W w v ;;ₛ pc3 n W w v ;;ₛ pc4 n W w v ;;ₛ
  pc5 n W w v ;;ₛ pc14 n W w v ;;ₛ pc15 n W w v ;;ₛ pc16 n W w v ;;ₛ pc17 n W w v

def At (n W : Nat) (w : Vec) (v : Values) :=
  Head (fun s => prepare n W w v {} = some s) (fun s => 0 < s.j) (recoveryBody n W w v)

variable {n W : Nat} {w : Vec} {v : Values}

theorem initialized (n W : Nat) (w : Vec) (v : Values) :
    ∃ s, prepare n W w v {} = some s ∧ Recovering n W w v s := by
  let first : Frame := {stride := W+1, tableSize := (n+1)*(W+1)}
  have init : Outer n W w v first := ⟨⟨rfl, rfl⟩, Nat.zero_le _, rfl⟩
  obtain ⟨x, hx, ⟨sz, le, tab⟩, done⟩ := rowsDone first init
  rw [show x.i = n by omega] at tab
  let start := {x with chosenSize := n, chosen := fun _ => 0, j := (n : Int), used := 0}
  have ready : Recovering n W w v start :=
    ⟨sz, tab, rfl, n, initial, rfl, rfl, rfl, Nat.le_refl _, Nat.zero_le _, rfl, rfl,
      fun _ _ => rfl, fun _ h h' => by omega⟩
  refine ⟨start, ?_, ready⟩
  have setup : pc5 n W w v
      {stride := W+1, tableSize := (n+1)*(W+1), table := fun _ => Int.ofNat 0 - Int.ofNat 0} =
        some x := hx
  simp only [prepare, Structured.seq, pc0, pc1, pc2, pc3, pc4, pc14, pc15, pc16, pc17,
    step, id, if_true, Option.some_bind, setup, start]
  rfl

theorem invariant {s : Frame} (h : At n W w v s) : Recovering n W w v s := by
  refine Head.invariant _ ?_ ?_ h
  · intro x hx
    obtain ⟨y, hy, ok⟩ := initialized n W w v
    rw [hx] at hy
    exact Option.some.inj hy ▸ ok
  · intro x inv cond
    obtain ⟨y, hy, ok, _⟩ := recoverStep x inv cond
    exact ⟨y, hy, ok⟩

theorem reachesExit (n W : Nat) (w : Vec) (v : Values) :
    ∃ t, At n W w v t ∧ ¬ 0 < t.j := by
  obtain ⟨s, hs, ready⟩ := initialized n W w v
  obtain ⟨t, ht, _⟩ := recoverDone s ready
  exact ⟨t, Head.exit (show At n W w v s from .start hs) (by unfold pc18 at ht; exact ht)⟩

/-- Local VCs use integer indices. Project only nonnegative coordinates;
    no premise about the contents of a negative address can enter a proof. -/
def Facts (count cap : Int) (val : Int → Int) (mass : Int → Nat)
    (tab : Int → Int) (bits : Int → Nat) (j used : Int) : Prop :=
  let d := flat (fun i => mass i) (fun i => val i) count.toNat cap.toNat
  ∃ (a : Cursor) (k : Nat), j = k ∧ used = a.used ∧
    (∀ i : Nat, bits i = a.chosen i) ∧
    (∀ i c : Nat, tab (i * (cap.toNat+1) + c : Nat) = d i c) ∧
    Recovered (fun i => mass i) count.toNat cap.toNat d k a

theorem expose {s : Frame} (h : At n W w v s) :
    Facts n W (fun i => v i.toNat) (fun i => w i.toNat)
      (fun i => s.table i.toNat) (fun i => s.chosen i.toNat) s.j s.used := by
  obtain ⟨_, tab, _, k, a, hj, choice, used, recov⟩ := invariant h
  have nat (i : Nat) : Int.toNat (i : Int) = i := by omega
  simp only [Facts, nat, tab, choice, used]
  exact ⟨a, k, hj, rfl, fun _ => rfl, fun _ _ => rfl, recov⟩

variable {count cap j used : Int} {val tab : Int → Int} {mass bits : Int → Nat}

/-- The value comparison itself is not a capacity check. The missing
    implication follows from the recurrence in the projected state. -/
theorem take (h : Facts count cap val mass tab bits j used) (hc : 0 ≤ cap) (go : 0 < j)
    (improved : tab ((j-1)*(cap+1)+(cap-used)) < tab (j*(cap+1)+(cap-used))) :
    used + (mass (j-1) : Int) ≤ cap := by
  obtain ⟨a, k, hj, hu, _, cells, ok⟩ := h
  let r := cap.toNat - a.used
  have fits := ok.2.1
  have room : cap-used = (r : Int) := by dsimp [r]; omega
  have width : cap+1 = ((cap.toNat+1 : Nat) : Int) := by omega
  cases k with
  | zero => omega
  | succ l =>
    have prev : j-1 = (l : Int) := by omega
    rw [prev, width, room, hj, ← Int.natCast_mul, ← Int.natCast_add, ← Int.natCast_mul,
      ← Int.natCast_add, cells, cells] at improved
    have recStep := (flatRows (fun i => mass i) (fun i => val i) count.toNat cap.toNat).step
      l r ok.1 (Nat.sub_le _ _)
    by_cases fit : mass l ≤ r
    · rw [prev]
      dsimp [r] at fit
      omega
    · rw [if_neg fit] at recStep
      rw [recStep] at improved
      omega

private theorem snocTotal (xs : List Int) (x : Int) : (xs ++ [x]).sum = xs.sum + x := by
  induction xs with
  | nil => simp
  | cons y ys ih => simp [ih, Int.add_assoc]

theorem listTotal (n : Nat) (f : Nat → Int) :
    ((List.range n).map f).sum = sumI n f := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.range_succ, snocTotal, ih, sumI]

theorem finish (h : Facts count cap val mass tab bits j used) (hn : 0 ≤ count)
    (hc : 0 ≤ cap) (done : ¬ 0 < j) :
    ((List.range count.toNat).map (fun i : Nat => (bits i : Int) * val i)).sum =
      tab (count*(cap+1)+cap) := by
  obtain ⟨a, k, hj, _, choices, cells, ok⟩ := h
  have zero : k = 0 := by omega
  subst k
  let d := flat (fun i => mass i) (fun i => val i) count.toNat cap.toNat
  have tr : Backtrack (fun i => mass i) count.toNat cap.toNat d a.chosen a.history :=
    ⟨ok.2.2.2.1, fun i hi => ok.2.2.2.2.2 i (Nat.zero_le _) hi⟩
  have eq := (backtrackOptimal (flatRows _ (fun i => val i) _ _) tr).2.2.1
  have addr : count*(cap+1)+cap =
      ((count.toNat*(cap.toNat+1)+cap.toNat : Nat) : Int) := by
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one,
      Int.toNat_of_nonneg hn, Int.toNat_of_nonneg hc]
  rw [addr, cells, listTotal]
  have swap : (fun i : Nat => (bits i : Int) * val i) =
      (fun i : Nat => val i * (a.chosen i : Int)) := by
    funext i
    rw [choices, Int.mul_comm]
  rw [swap]
  exact eq

/-- The head is a semantic precondition, not an unproved recurrence.
    The vector projections do not constrain negative indices. -/
def Reached (count cap : Int) (val : Int → Int) (mass : Int → Nat)
    (tab : Int → Int) (bits : Int → Nat) (j used : Int) : Prop :=
  ∃ s : Frame, At count.toNat cap.toNat (fun i => mass i) (fun i => val i) s ∧
    (∀ i : Nat, tab i = s.table i) ∧ (∀ i : Nat, bits i = s.chosen i) ∧
    j = s.j ∧ used = s.used

theorem project {s : Frame} (h : At n W w v s) :
    Reached n W (fun i => v i.toNat) (fun i => w i.toNat)
      (fun i => s.table i.toNat) (fun i => s.chosen i.toNat) s.j s.used := by
  have nat (i : Nat) : Int.toNat (i : Int) = i := by omega
  simp only [Reached, nat]
  exact ⟨s, h, fun _ => rfl, fun _ => rfl, rfl, rfl⟩

theorem valid (head : Reached count cap val mass tab bits j used)
    (hn : 0 ≤ count) (hc : 0 ≤ cap) : Facts count cap val mass tab bits j used := by
  obtain ⟨s, h, table, chosen, rfl, rfl⟩ := head
  have nat (i : Nat) : Int.toNat (i : Int) = i := by omega
  have ok := expose h
  simp only [Facts, nat, Int.toNat_of_nonneg hn, Int.toNat_of_nonneg hc,
    table, chosen] at ok ⊢
  exact ok

end
end ORProof.TableCut
