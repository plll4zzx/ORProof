import ORProof.TableProgram

namespace ORProof.TableProgram
open Structured Indexed Knapsack TableLoop
noncomputable section
set_option maxHeartbeats 1200000
variable {n W : Nat} {w : Vec} {v : Values}

def Sized (n W : Nat) (s : Frame) : Prop :=
  s.stride = W+1 ∧ s.tableSize = (n+1)*(W+1)

def Inner (n W : Nat) (w : Vec) (v : Values) (i : Nat) (s : Frame) : Prop :=
  Sized n W s ∧ s.i = i ∧ s.c ≤ W+1 ∧
  s.table = sweep (W+1) (entry w v) i (fill (W+1) (entry w v) 0 i) s.c

theorem columns {i : Nat} (hi : i < n) (s : Frame) (init : Inner n W w v i s) :
    ∃ t, pc7 n W w v s = some t ∧ Inner n W w v i t ∧ ¬ t.c ≤ W := by
  unfold pc7
  refine Structured.total _ ?_ ?_ s init
  · rintro x ⟨⟨stride, _⟩, _, bound, _⟩
    simp only [stride, Int.ofNat_eq_coe]
    omega
  · rintro x ⟨⟨stride, size⟩, rowId, bound, mem⟩ hc
    have addr := addresses hi (show x.c < W+1 by omega)
    have write := addr.2.2
    have read : i*(W+1)+x.c < (n+1)*(W+1) := by omega
    simp only [pc8, pc9, pc10, pc11, pc12, Structured.seq, step, branch, if_true,
      Option.some_bind, stride, size, rowId, read, hi]
    by_cases take : w i ≤ x.c
    · have safe : 0 ≤ Int.ofNat (i*(W+1)+x.c) - Int.ofNat (w i) := by simp only [Int.ofNat_eq_coe]; omega
      have pos : (Int.ofNat (i*(W+1)+x.c) - Int.ofNat (w i)).toNat = i*(W+1)+(x.c-w i) := by
        have := (takeAddress i x.c (w i) (W+1) take (by omega)).1
        simp only [Int.ofNat_eq_coe]
        omega
      have ok : i*(W+1)+(x.c-w i) < (n+1)*(W+1) := by omega
      simp only [step, if_pos take, hi, safe, pos, ok, and_self, if_true, Option.some_bind, write]
      refine ⟨_, rfl, ?_⟩
      refine ⟨⟨⟨rfl, rfl⟩, rfl, Nat.succ_le_succ hc, ?_⟩, by simp only [Int.ofNat_eq_coe]; omega⟩
      simp only [sweep, entry, row, if_pos take, mem]
    · simp only [step, if_neg take, Option.some_bind, write, if_true]
      refine ⟨_, rfl, ?_⟩
      refine ⟨⟨⟨rfl, rfl⟩, rfl, Nat.succ_le_succ hc, ?_⟩, by simp only [Int.ofNat_eq_coe]; omega⟩
      simp only [sweep, entry, row, if_neg take, mem]

def Outer (n W : Nat) (w : Vec) (v : Values) (s : Frame) : Prop :=
  Sized n W s ∧ s.i ≤ n ∧ s.table = fill (W+1) (entry w v) 0 s.i

theorem rowsDone (s : Frame) (init : Outer n W w v s) :
    ∃ t, pc5 n W w v s = some t ∧ Outer n W w v t ∧ ¬ t.i < n := by
  unfold pc5
  refine Structured.total _ ?_ ?_ s init
  · rintro x ⟨_, bound, _⟩
    simp only [Int.ofNat_eq_coe]
    omega
  · rintro x ⟨sz, _, mem⟩ hi
    have start : Inner n W w v x.i {x with c := 0} := ⟨sz, rfl, Nat.zero_le _, mem⟩
    obtain ⟨t, h, ⟨szt, eq, le, ok⟩, done⟩ := columns hi _ start
    have last : t.c = W+1 := by omega
    simp only [pc6, pc13, Structured.seq, step, if_true, Option.some_bind, h]
    refine ⟨_, rfl, ⟨szt, by dsimp; omega, ?_⟩, by simp only [Int.ofNat_eq_coe]; omega⟩
    simp only [fill, eq, ok, last]

/-- Executable state has only a running load. The existential cursor
    supplies the history needed to reason about the processed suffix. -/
def Recovering (n W : Nat) (w : Vec) (v : Values) (s : Frame) : Prop :=
  Sized n W s ∧ s.table = fill (W+1) (entry w v) 0 n ∧ s.chosenSize = n ∧
  ∃ (j : Nat) (a : Cursor), s.j = (j : Nat) ∧ s.chosen = a.chosen ∧ s.used = a.used ∧
    Recovered w n W (flat w v n W) j a

def recoveryBody (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  Structured.seq (pc19 n W w v)
    (Structured.seq (pc20 n W w v) (Structured.seq (pc21 n W w v) (pc23 n W w v)))

theorem recoverStep :
    ∀ x, Recovering n W w v x → (0 : Int) < x.j →
      ∃ t, recoveryBody n W w v x = some t ∧ Recovering n W w v t ∧ t.j < x.j := by
  unfold recoveryBody
  rintro x ⟨⟨stride, size⟩, mem, len, j, a, hj, chosen, used, recov⟩ go
  cases j with
  | zero => simp [hj] at go
  | succ k =>
    have hk : k < n := recov.1
    have hnext := backwardPreserves (flatRows w v n W) k a recov
    let r := W-a.used
    have room : (W : Int) - a.used = (r : Int) := by
      exact (Int.ofNat_sub recov.2.1).symm
    have pos : ((k+1 : Nat) : Int) - 1 = (k : Int) := by omega
    have atIndex (l : Nat) :
        (l : Int) * (W+1 : Nat) + r = ((l*(W+1)+r : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul]
    have nonneg (l : Nat) : (0 : Int) ≤ l := by omega
    have nat (l : Nat) : Int.toNat (l : Int) = l := by omega
    have addr := addresses hk (show r < W+1 by dsimp [r]; omega)
    have lower : k*(W+1)+r < (n+1)*(W+1) := by omega
    have upper : (k+1)*(W+1)+r < (n+1)*(W+1) := by omega
    have branchEq : (x.table (k*(W+1)+r) < x.table ((k+1)*(W+1)+r)) ↔
        flat w v n W k r < flat w v n W (k+1) r := by rw [mem]; rfl
    simp only [pc19, pc20, pc21, pc22, pc23, Structured.seq, step, branch, if_true,
      Option.some_bind, stride, size, hj, used, chosen, len, Int.ofNat_eq_coe,
      Int.natCast_one, pos, room, atIndex, nonneg, nat,
      lower, upper, and_self, branchEq]
    by_cases take : flat w v n W k r < flat w v n W (k+1) r
    · simp only [if_pos take, step, nonneg, nat, hk, and_self,
        if_true, Option.some_bind]
      refine ⟨_, rfl, ?_⟩
      refine ⟨⟨⟨rfl, rfl⟩, mem, rfl, k, _, rfl, ?_, ?_, hnext⟩, by simp; omega⟩ <;>
        simp only [backward, ← show r = W-a.used from rfl, take, decide_true, if_true, Indexed.put] <;> rfl
    · simp only [if_neg take, Option.some_bind, step, if_true]
      refine ⟨_, rfl, ?_⟩
      refine ⟨⟨⟨rfl, rfl⟩, mem, rfl, k, _, rfl, ?_, ?_, hnext⟩, by simp; omega⟩ <;>
        simp only [backward, ← show r = W-a.used from rfl, take, decide_false, Bool.false_eq_true,
          if_false]

theorem recoverDone (s : Frame) (init : Recovering n W w v s) :
    ∃ t, pc18 n W w v s = some t ∧ Recovering n W w v t ∧ ¬ Int.ofNat 0 < t.j := by
  unfold pc18
  refine Structured.total _ ?_ ?_ s init
  · rintro x ⟨_, _, _, j, a, hj, _, used, recov⟩
    have := recov.1
    have := recov.2.1
    simp only [Int.ofNat_eq_coe]
    omega
  · exact recoverStep

/-- The postcondition covers termination, successful run-time assertions,
    the returned decision, its weight, and global optimality. -/
def Solves (p : Nat → Nat → Vec → Values → Code Frame) : Prop :=
  ∀ n W w v, ∃ t, p n W w v {} = some t ∧ t.answer = t.chosen ∧
    t.used = weight w n t.answer ∧ feasible w n W t.answer ∧
    value v n t.answer = t.table (n*(W+1)+W) ∧
    (∀ y, feasible w n W y → value v n y ≤ value v n t.answer) ∧
    (∀ k, k < n → t.answer k = (runTable w v n W).chosen k)

theorem correct : Solves program := by
  intro n W w v
  let first : Frame := {stride := W+1, tableSize := (n+1)*(W+1)}
  have init : Outer n W w v first := ⟨⟨rfl, rfl⟩, Nat.zero_le _, rfl⟩
  obtain ⟨x, hx, ⟨sz, le, tab⟩, done⟩ := rowsDone first init
  rw [show x.i = n by omega] at tab
  let start := {x with chosenSize := n, chosen := fun _ => 0, j := (n : Int), used := 0}
  have ready : Recovering n W w v start :=
    ⟨sz, tab, rfl, n, initial, rfl, rfl, rfl, Nat.le_refl _, Nat.zero_le _, rfl, rfl,
      fun _ _ => rfl, fun _ h h' => by omega⟩
  obtain ⟨y, hy, ⟨⟨stride, size⟩, mem, len, j, a, hj, chosen, used, recov⟩, endLoop⟩ :=
    recoverDone start ready
  have zero : j = 0 := by simp only [Int.ofNat_eq_coe] at endLoop; omega
  subst j
  have trace : Backtrack w n W (flat w v n W) a.chosen a.history :=
    ⟨recov.2.2.2.1, fun k hk => recov.2.2.2.2.2 k (Nat.zero_le _) hk⟩
  have rows := flatRows w v n W
  obtain ⟨mass, feasibleY, obj, opt⟩ := backtrackOptimal rows trace
  have capacity : y.used ≤ W := used ▸ recov.2.1
  have address : n*y.stride+W < y.tableSize := by
    rw [stride, size, Nat.succ_mul]; omega
  have sumOK : sumI n (fun i => (Int.ofNat (y.chosen i)) * v i) =
      y.table (n*y.stride+W) := by
    simp only [chosen, stride, mem, Int.ofNat_eq_coe]
    have eq : (fun i => (a.chosen i : Int) * v i) = (fun i => v i * (a.chosen i : Int)) :=
      funext fun i => Int.mul_comm _ _
    rw [eq]
    exact obj
  have valid : ∀ h : Nat, h < n → h < y.chosenSize ∧ h < n := by
    intro h lt
    exact ⟨len.symm ▸ lt, lt⟩
  have pass : pc26 n W w v y = some y := by
    unfold pc26 step
    exact if_pos ⟨valid, address, sumOK⟩
  have exit : pc27 n W w v y = some {y with answer := y.chosen} := by
    unfold pc27 step
    exact if_pos len
  refine ⟨{y with answer := y.chosen}, ?_, rfl, ?_⟩
  · have setup : pc5 n W w v
        {stride := W+1, tableSize := (n+1)*(W+1), table := fun _ => Int.ofNat 0 - Int.ofNat 0} =
          some x := hx
    have prep : pc18 n W w v
        {x with chosenSize := n, chosen := fun _ => 0, j := Int.ofNat n - Int.ofNat 0, used := 0} =
          some y := by
      simpa only [Int.ofNat_eq_coe, Int.natCast_zero, Int.sub_zero] using hy
    simp only [program, Structured.seq, pc0, pc1, pc2, pc3, pc4, pc14, pc15, pc16, pc17,
      pc24, pc25, step, id, if_true, Option.some_bind, setup, prep, pass, exit, capacity]
  · simp only [chosen, used, mem]
    exact ⟨recov.2.2.1.trans mass, feasibleY, obj, opt, (matchesRun rows trace).2.2⟩

end
end ORProof.TableProgram
