/- A rectangular domain with an arbitrary admissibility predicate, integral
   scores and a zero-valued outside option. No finiteness bound on either axis. -/
namespace ORProof.GridSearch

structure Grid where
  rows : Nat
  cols : Nat
  allow : Nat → Nat → Prop
  score : Nat → Nat → Int

structure Pick where
  gain : Int
  row : Nat
  col : Nat

variable {g : Grid} {i j a b k : Nat} {xs : List Int} {tag : Int} {u : Pick}

theorem bound (hi : i < g.rows) (hj : j < g.cols) :
    i*g.cols+j < g.rows*g.cols := by
  have h := Nat.mul_le_mul_right g.cols hi
  rw [Nat.succ_mul] at h
  omega

theorem injective (hj : j < g.cols) (hb : b < g.cols)
    (eq : a*g.cols+b = i*g.cols+j) : a = i ∧ b = j := by
  have order (x y z : Nat) (lt : x < y) (hz : z < g.cols) :
      x*g.cols+z < y*g.cols := by
    have := Nat.mul_le_mul_right g.cols lt
    rw [Nat.succ_mul] at this
    omega
  by_cases h : a < i
  · have := order a i b h hb
    omega
  by_cases h' : i < a
  · have := order i a j h' hj
    omega
  have h : a = i := by omega
  subst a
  exact ⟨rfl,by omega⟩

/-- An exact table up to k. Unvisited cells must still be blank. -/
def Table (g : Grid) (tag : Int) (k : Nat) (xs : List Int) : Prop :=
  xs.length = g.rows*g.cols ∧ ∀ a b, a < g.rows → b < g.cols → ∀ t : Int,
    xs[a*g.cols+b]? = some t →
    (t = tag ↔ a*g.cols+b < k ∧ g.allow a b)

theorem blank (different : (0 : Int) ≠ tag) :
    Table g tag 0 (List.replicate (g.rows*g.cols) 0) := by
  refine ⟨by simp,?_⟩
  intro a b ha hb t hit
  simp [List.getElem?_replicate,bound ha hb] at hit
  subst t
  simp [different]

theorem mark (old : Table g tag (i*g.cols+j) xs) (hj : j < g.cols)
    (yes : g.allow i j) :
    Table g tag (i*g.cols+j+1) (xs.set (i*g.cols+j) tag) := by
  refine ⟨by simp [old.1],?_⟩
  intro a b ha hb t hit
  rw [List.getElem?_set] at hit
  by_cases same : a*g.cols+b = i*g.cols+j
  · obtain ⟨rfl,rfl⟩ := injective hj hb same
    simpa [old.1,bound ha hb,yes,eq_comm] using hit
  · simp [same,Ne.symm same] at hit
    rw [old.2 a b ha hb t hit]
    exact and_congr (by omega) Iff.rfl

theorem omitCell (old : Table g tag (i*g.cols+j) xs) (hj : j < g.cols)
    (no : ¬g.allow i j) : Table g tag (i*g.cols+j+1) xs := by
  refine ⟨old.1,?_⟩
  intro a b ha hb t hit
  rw [old.2 a b ha hb t hit]
  by_cases same : a*g.cols+b = i*g.cols+j
  · obtain ⟨rfl,rfl⟩ := injective hj hb same
    simp [no]
  · exact and_congr (by omega) Iff.rfl

theorem read (h : Table g tag (g.rows*g.cols) xs) (hi : i < g.rows) (hj : j < g.cols) :
    ∃ t, xs[i*g.cols+j]? = some t ∧ (t = tag ↔ g.allow i j) := by
  have lt : i*g.cols+j < xs.length := by rw [h.1]; exact bound hi hj
  refine ⟨_,List.getElem?_eq_getElem lt,?_⟩
  simpa [bound hi hj] using h.2 i j hi hj _ (List.getElem?_eq_getElem lt)

/-- Attainment and dominance are separate. A better value without a
    feasible witness is insufficient, as is a witness with no upper bound. -/
def Best (g : Grid) (k : Nat) (u : Pick) : Prop :=
  0 ≤ u.gain ∧
  (0 < u.gain → u.row < g.rows ∧ u.col < g.cols ∧ u.row*g.cols+u.col < k ∧
    g.allow u.row u.col ∧ g.score u.row u.col = u.gain) ∧
  ∀ a b, a < g.rows → b < g.cols → a*g.cols+b < k → g.allow a b → g.score a b ≤ u.gain

theorem initial (g : Grid) : Best g 0 ⟨0,0,0⟩ := by simp [Best]

theorem keep (old : Best g (i*g.cols+j) u) (hj : j < g.cols)
    (h : g.allow i j → g.score i j ≤ u.gain) : Best g (i*g.cols+j+1) u := by
  refine ⟨old.1,fun pos => ?_,?_⟩
  · obtain ⟨a,b,c,d,e⟩ := old.2.1 pos
    exact ⟨a,b,Nat.lt_succ_of_lt c,d,e⟩
  · intro a b ha hb visit ok
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ visit) with prev|here
    · exact old.2.2 a b ha hb prev ok
    · obtain ⟨rfl,rfl⟩ := injective hj hb here
      exact h ok

theorem improve (old : Best g (i*g.cols+j) u) (hi : i < g.rows) (hj : j < g.cols)
    (ok : g.allow i j) (better : u.gain < g.score i j) :
    Best g (i*g.cols+j+1) ⟨g.score i j,i,j⟩ := by
  refine ⟨Int.le_trans old.1 (Int.le_of_lt better),fun _ => ⟨hi,hj,Nat.lt_succ_self _,ok,rfl⟩,?_⟩
  intro a b ha hb visit yes
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ visit) with prev|here
  · exact Int.le_trans (old.2.2 a b ha hb prev yes) (Int.le_of_lt better)
  · obtain ⟨rfl,rfl⟩ := injective hj hb here
    exact Int.le_refl _

end ORProof.GridSearch

run_cmd ORProof.audit `ORProof.GridSearch.bound
run_cmd ORProof.audit `ORProof.GridSearch.injective
run_cmd ORProof.audit `ORProof.GridSearch.blank
run_cmd ORProof.audit `ORProof.GridSearch.mark
run_cmd ORProof.audit `ORProof.GridSearch.omitCell
run_cmd ORProof.audit `ORProof.GridSearch.read
run_cmd ORProof.audit `ORProof.GridSearch.initial
run_cmd ORProof.audit `ORProof.GridSearch.keep
run_cmd ORProof.audit `ORProof.GridSearch.improve
