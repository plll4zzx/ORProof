import ORProof.Head
import ORProof.TableProgram

namespace ORProof.Scan
open Structured Indexed Knapsack
open TableProgram (Frame)
noncomputable section
local infixr:60 " ;;ₛ " => ORProof.Structured.seq

/-- Take the next item exactly when it fits. No assumption on its value. -/
def body (n W : Nat) (w : Vec) : Code Frame :=
  branch (fun s => s.i < n) (fun s => s.used + w s.i ≤ W)
    (step (fun s => s.i < s.chosenSize ∧ s.i < n)
      (fun s => {s with chosen := put s.chosen s.i 1, used := s.used + w s.i})) some ;;ₛ
  step (fun _ => True) (fun s => {s with i := s.i+1})

def scan (n W : Nat) (w : Vec) : Code Frame :=
  loop (fun s => s.i ≤ n ∧ s.used ≤ W) (fun s => s.i < n)
    (fun s => (n : Int) - s.i) (body n W w)

def program (n W : Nat) (w : Vec) (_ : Values) : Code Frame :=
  step (fun _ => True) (fun s => {s with chosenSize := n, chosen := fun _ => 0}) ;;ₛ
  step (fun _ => True) (fun s => {s with i := 0}) ;;ₛ
  step (fun _ => True) (fun s => {s with used := 0}) ;;ₛ
  scan n W w ;;ₛ step (fun s => s.used ≤ W) id ;;ₛ
  step (fun s => s.chosenSize = n) (fun s => {s with answer := s.chosen})

def Inv (n W : Nat) (w : Vec) (s : Frame) : Prop :=
  s.chosenSize = n ∧ s.i ≤ n ∧ s.used ≤ W ∧ weight w s.i s.chosen = s.used ∧
    (∀ j, j < s.i → s.chosen j < 2) ∧ (∀ j, s.i ≤ j → s.chosen j = 0)

variable {n W : Nat} {w : Vec}

theorem advance (s : Frame) (ok : Inv n W w s) (go : s.i < n) :
    ∃ t, body n W w s = some t ∧ Inv n W w t ∧ (n : Int) - t.i < (n : Int) - s.i := by
  obtain ⟨size, _, bounded, mass, binary, empty⟩ := ok
  by_cases fit : s.used + w s.i ≤ W
  · let x := put s.chosen s.i 1
    let t := {s with i := s.i+1, chosen := x, used := s.used + w s.i}
    have prev : weight w s.i x = s.used :=
      (prefixUnchanged w (fun _ => 0) s.chosen s.i 1).1.trans mass
    refine ⟨t, ?_, ⟨size, go, fit, ?_, ?_, ?_⟩, ?_⟩
    · simp [body, branch, Structured.seq, step, size, go, fit, x, t]
    · change weight w s.i x + w s.i * x s.i = _
      rw [prev, show x s.i = 1 from if_pos rfl, Nat.mul_one]
    · intro j hj
      change j < s.i+1 at hj
      change x j < 2
      by_cases eq : j = s.i
      · simp [x, put, eq]
      · rw [show x j = s.chosen j from if_neg eq]
        exact binary j (by omega)
    · intro j hj
      change s.i+1 ≤ j at hj
      exact (if_neg (by omega) : x j = s.chosen j).trans (empty _ (by omega))
    · dsimp [t]; omega
  · refine ⟨{s with i := s.i+1}, ?_, ⟨size, go, bounded, ?_, ?_, ?_⟩, ?_⟩
    · simp [body, branch, Structured.seq, step, go, fit]
    · change weight w s.i s.chosen + w s.i * s.chosen s.i = _
      simp [mass, empty _ (Nat.le_refl _)]
    · intro j hj
      change j < s.i+1 at hj
      by_cases prev : j < s.i
      · exact binary _ prev
      · change s.chosen j < 2
        rw [empty _ (by omega)]
        decide
    · exact fun j h => empty _ (Nat.le_trans (Nat.le_succ _) h)
    · simp; omega

def initial (n : Nat) : Frame := {chosenSize := n}

def At (n W : Nat) (w : Vec) :=
  Head (fun s => s = initial n) (fun s => s.i < n) (body n W w)

theorem ready (n W : Nat) (w : Vec) : Inv n W w (initial n) :=
  ⟨rfl, Nat.zero_le _, Nat.zero_le _, rfl, fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ _ => rfl⟩

theorem invariant {s : Frame} (h : At n W w s) : Inv n W w s := by
  refine Head.invariant _ ?_ ?_ h
  · rintro _ rfl
    exact ready _ _ _
  · intro s hs go
    obtain ⟨t, step, ht, _⟩ := advance s hs go
    exact ⟨t, step, ht⟩

theorem correct (n W : Nat) (w : Vec) (v : Values) :
    ∃ t, program n W w v {} = some t ∧ feasible w n W t.answer ∧ weight w n t.answer = t.used := by
  have run : ∃ s, scan n W w (initial n) = some s ∧ At n W w s ∧ ¬ s.i < n := by
    unfold scan
    apply total (At n W w)
    · intro x hx
      obtain ⟨_, lt, bounded, _⟩ := invariant hx
      exact ⟨⟨lt, bounded⟩, by omega⟩
    · intro x hx go
      obtain ⟨t, ht, _, dec⟩ := advance x (invariant hx) go
      exact ⟨t, ht, .back hx go ht, dec⟩
    · exact .start rfl
  obtain ⟨s, hs, head, done⟩ := run
  obtain ⟨size, lt, bounded, mass, binary, _⟩ := invariant head
  rw [show s.i = n by omega] at mass binary
  refine ⟨{s with answer := s.chosen}, ?_, ⟨binary, by rw [mass]; exact bounded⟩, mass⟩
  have start : scan n W w {chosenSize := n, chosen := fun _ => 0, i := 0, used := 0} = some s := hs
  simp only [program, step, Structured.seq, if_true, Option.some_bind, start, size, bounded, id]

end
end ORProof.Scan
