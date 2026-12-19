"""Specialize the verified scan and packing machines with executable choice policies."""
from formal.indexed import expr
from .move_first import _shape, verify as verify


def implementation(program, task):
    blocks, _, _ = _shape(program, task)
    x, y = (expr(arg, {blocks.slot("load"): "s.load"}, reads={("s.load", "0"), ("s.load", "1")})
            for arg in blocks["least"].args[2])
    env = {blocks.slot("load"): "s.load", blocks.slot("cursor"): "s.i", blocks.slot("machine"): "a",
           blocks.slot("position"): "(job f s.i)", blocks.slot("least"): f"(pick {x} {y})"}
    weight = expr(blocks["choice"].args[3], env, reads={("s.load", "a")})
    return f"""open ORProof.Refinement

def scanner (n : Nat) (p : Vec) : Driver (search n p) where
  guard := by intro s; simp only [search]; infer_instance
  legal := by intro s a; simp only [search]; infer_instance
  domain := [()]
  cover := by intros; simp
  score _ _ := 0

def policy (n : Nat) (p : Vec) (f : Nat) : Driver (schedule n p f) where
  guard := by intro s; simp only [schedule]; infer_instance
  legal := by intro s a; simp only [schedule]; infer_instance
  domain := List.range 2
  cover := by intro s a h; exact List.mem_range.mpr h.1
  score s a := Int.ofNat {weight}

def exported (n : Nat) (p : Vec) : Option (Nat × Nat × List Nat × Vec) :=
  if n = 0 then some (0, 0, [], (startState n p).plan)
  else do
    let (xs, f) ← drive (scanner n p) (scanRank n (startScan n p) + 1) (startScan n p)
    let (ys, m) ← drive (policy n p f) (packRank n (startState n p) + 1) (startState n p)
    pure (xs.length + 1, ys.length + 1, ys, m)

def observeRun (n : Nat) (p : Vec) : Option (List (List Nat)) := do
  let (k, l, ys, m) ← exported n p
  pure [ys, [k, l], (List.range n).map m]

def realizes (n : Nat) (p : Vec) (k l : Nat) (ys : List Nat) (m : Vec) : Prop :=
  if n = 0 then k = 0 ∧ l = 0 ∧ ys = [] ∧ m = (startState n p).plan
  else ∃ xs f, Follows (scanner n p) (startScan n p) xs f ∧
    Follows (policy n p f) (startState n p) ys m ∧ k = xs.length + 1 ∧ l = ys.length + 1

theorem checkedExport (n : Nat) (p : Vec) :
    ∃ k l ys m, exported n p = some (k, l, ys, m) ∧ realizes n p k l ys m ∧
      k ≤ scanRank n (startScan n p) + 1 ∧ l ≤ packRank n (startState n p) + 1 ∧ post n p m := by
  have h := (checkedLoop n p).2.2
  unfold runFamily at h
  by_cases hz : n = 0
  · rw [if_pos hz] at h
    exact ⟨0, 0, [], _, by simp [exported, hz], by simp [realizes, hz],
      Nat.zero_le _, Nat.zero_le _, h⟩
  · rw [if_neg hz] at h
    obtain ⟨xs, f, r1, h1, b1, next⟩ := transfer (scanner n p) _ _ _ h
    obtain ⟨ys, m, r2, h2, b2, result⟩ := transfer (policy n p f) _ _ _ next
    refine ⟨_, _, ys, m, ?_, ?_, b1, b2, result⟩
    · simp [exported, hz, r1, r2]
    · rw [realizes, if_neg hz]
      exact ⟨xs, f, h1, h2, rfl, rfl⟩
"""


def observe(task, instance):
    params = dict(instance.parameters)
    return f"observeRun {params['n']} (fun j => ({list(params['p'])} : List Nat)[j]?.getD 0)"
