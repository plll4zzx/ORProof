/- Exact integer split, dual pruning, contradictions and derived cuts.
   A row address always refers to the current subproblem. -/
namespace ORProof.SparseBranch
open ORProof.SparseDual ORProof.SparseBytes

def Bound (m : Model) (z : Int) := ∀ x, Feasible m x → z ≤ dot x m.objective

def restrict (m : Model) (r : Row) := {m with rows := r :: m.rows}

theorem extend {m : Model} {x : Point} {r : Row} (h : Feasible m x) (hr : dot x r ≤ 0) :
    Feasible (restrict m r) x := by
  exact ⟨h.1,by simpa [restrict] using And.intro hr h.2⟩

theorem split (m : Model) (c : Row) (t z : Int)
    (left : Bound (restrict m ((0,-t)::c)) z)
    (right : Bound (restrict m ((0,t+1)::scale (-1) c)) z) : Bound m z := by
  intro x h
  by_cases e : dot x c ≤ t
  · exact left x (extend h (by rw [dot,h.1,Int.mul_one]; omega))
  · exact right x (extend h (by rw [dot,h.1,Int.mul_one,scaled]; omega))

theorem prune (m : Model) (z : Int) (ids : List (Nat × Nat)) (k b : Int)
    (ok : cert (pick m ids) m.objective k b = true) (pos : 0 < k) (gap : k*(z-1) < b) :
    Bound m z := fun x h => rounded ok pos gap x (picked m ids x h)

theorem empty (m : Model) (z : Int) (ids : List (Nat × Nat)) (b : Int)
    (ok : cert (pick m ids) [] 0 b = true) (pos : 0 < b) :
    Bound m z := fun x h => (impossible ok pos true x (picked m ids x h)).elim

theorem addCut (m : Model) (z : Int) (ids : List (Nat × Nat)) (c : Row) (k b t : Int)
    (ok : cert (pick m ids) c k b = true) (pos : 0 < k) (gap : k*(t-1) < b)
    (next : Bound (restrict m ((0,t)::scale (-1) c)) z) : Bound m z :=
  fun x h => next x (extend h (derive m ids c k b t ok pos gap x h))

-- One-sided relaxation needs a forward map and the right cost direction.
theorem liftBound {m n : Model} (f : Point → Point) (z : Int)
    (forward : ∀ x, Feasible m x → Feasible n (f x))
    (cost : ∀ x, Feasible m x → dot (f x) n.objective ≤ dot x m.objective)
    (h : Bound n z) : Bound m z :=
  fun x hx => Int.le_trans (h (f x) (forward x hx)) (cost x hx)

theorem combine {m a b : Model} (f g : Point → Point) (s t : Int)
    (forward : ∀ x, Feasible m x → Feasible a (f x) ∧ Feasible b (g x))
    (cost : ∀ x, Feasible m x →
      dot (f x) a.objective + dot (g x) b.objective ≤ dot x m.objective)
    (l : Bound a s) (r : Bound b t) : Bound m (s+t) := by
  intro x h
  obtain ⟨ha,hb⟩ := forward x h
  exact Int.le_trans (Int.add_le_add (l _ ha) (r _ hb)) (cost x h)

def submodel (m : Model) (rows : List Nat) (c : Row) : Model :=
  {m with rows := rows.map fun i => m.rows[i]?.getD [], objective := c}

theorem subset {m : Model} (rows : List Nat) (c : Row) {x : Point} (h : Feasible m x) :
    Feasible (submodel m rows c) x := by
  refine ⟨h.1,?_⟩
  simp only [submodel,List.mem_map]
  rintro r ⟨i,_,rfl⟩
  cases hi : m.rows[i]? with
  | none => exact Int.le_refl 0
  | some v => exact h.2 _ (List.mem_of_getElem? hi)

theorem relax (m : Model) (rows : List Nat) (z : Int)
    (h : Bound (submodel m rows m.objective) z) : Bound m z :=
  liftBound id z (fun _ h => subset rows _ h) (fun _ _ => Int.le_refl _) h

theorem decompose (m : Model) (i j : List Nat) (c d : Row) (s t z : Int)
    (eq : splitZero 20 1 (c ++ d ++ scale (-1) m.objective) = true)
    (sum : s + t = z)
    (l : Bound (submodel m i c) s) (r : Bound (submodel m j d) t) : Bound m z := by
  rw [← sum]
  refine combine id id s t (fun _ h => ⟨subset i c h,subset j d h⟩) ?_ l r
  intro x _
  have := vanishes x 20 1 _ eq
  rw [append,append,scaled] at this
  change dot x c + dot x d ≤ dot x m.objective
  omega

def zeroCost (m : Model) := {m with objective := []}

theorem unsat (m : Model) (h : Bound (zeroCost m) 1) : ∀ x, ¬Feasible m x := by
  intro x hx
  exact (by decide : ¬ (1 : Int) ≤ 0) (h x hx)

end ORProof.SparseBranch
