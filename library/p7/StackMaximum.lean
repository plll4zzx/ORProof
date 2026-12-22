namespace ORProof.Segment
open StackMachine Indexed

def runningMax (v : Nat → Int) : Nat → Int
  | 0 => v 0
  | n+1 => max (runningMax v n) (v (n+1))

def maxWithZeroDefault (v : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => runningMax v n

theorem runningPositive (v : Nat → Int) (n : Nat) :
    0 < runningMax v n ↔ ∃ i, i ≤ n ∧ 0 < v i := by
  induction n with
  | zero => simp [runningMax]
  | succ n ih =>
    rw [runningMax,show ∀ a b : Int, 0 < max a b ↔ 0 < a ∨ 0 < b by intros; omega,ih]
    constructor
    · rintro (⟨i,h,e⟩|h)
      · exact ⟨i,by omega,e⟩
      · exact ⟨_,Nat.le_refl _,h⟩
    · rintro ⟨i,h,e⟩
      by_cases eq : i = n+1
      · exact .inr (eq ▸ e)
      · exact .inl ⟨i,by omega,e⟩

theorem maxPositive (v : Nat → Int) (n : Nat) :
    0 < maxWithZeroDefault v n ↔ ∃ i, i < n ∧ 0 < v i := by
  cases n with
  | zero => simp [maxWithZeroDefault]
  | succ n => simp only [maxWithZeroDefault,runningPositive,Nat.lt_succ_iff]

/-- The default applies only to empty vectors. In particular, a nonempty
    vector of strictly negative values has a strictly negative maximum. -/
theorem signedPeak {p : Program} {f : Frame} {size t : Term} {n : Nat} {v : Nat → Int}
    (length : Yields p f size (↑n))
    (body : ∀ i, i < n → Computes (evalTerm p f none [↑i] t) (v i)) :
    Yields p f (.maximum size t (.num 0)) (maxWithZeroDefault v n) := by
  intro a
  obtain ⟨b,h,k⟩ := length a
  unfold value at h
  cases n with
  | zero =>
    refine ⟨b,?_,k⟩
    simp [value,evalTerm,bind,StateT.bind,h,guard,pure,StateT.pure,maxWithZeroDefault]
  | succ n =>
    let start := {b with counts := {b.counts with comparisons := b.counts.comparisons + n}}
    obtain ⟨c,first,fc⟩ := body 0 (by omega) start
    obtain ⟨d,e,l⟩ := accumulate (fun i => evalTerm p f none [↑i+1] t) max
      (fun i => v (i+1)) (runningMax v) n
      (fun i hi => by simpa using body (i+1) (by omega)) (by intros; rfl) c
    have kc : Keeps b start := ⟨rfl,rfl⟩
    refine ⟨d,?_,((k.trans kc).trans fc).trans l⟩
    simp only [value,evalTerm,bind,StateT.bind,h,Option.bind,guard,Int.ofNat_nonneg,
      ↓reduceIte,pure,StateT.pure]
    change ((evalTerm p f none [↑(0:Nat)] t start).bind _) = _
    rw [first]
    exact e

theorem maxSource (n : Nat) (v : Nat → Int) :
    FamilySource.maxI n v = maxWithZeroDefault v n := by
  cases n with
  | zero => rfl
  | succ n =>
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [FamilySource.maxI,ih]
      rfl

theorem maxNonpos (n : Nat) (v : Nat → Int) :
    FamilySource.maxI n v ≤ 0 ↔ ∀ i, i < n → v i ≤ 0 := by
  rw [maxSource,← Int.not_lt,maxPositive]
  simp [Int.not_lt]

end ORProof.Segment

run_cmd ORProof.audit `ORProof.Segment.maxSource
run_cmd ORProof.audit `ORProof.Segment.maxNonpos

run_cmd ORProof.audit `ORProof.Segment.runningPositive
run_cmd ORProof.audit `ORProof.Segment.maxPositive
run_cmd ORProof.audit `ORProof.Segment.signedPeak
