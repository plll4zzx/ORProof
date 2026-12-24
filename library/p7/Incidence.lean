namespace ORProof.Incidence

abbrev Columns := List (List Nat)

theorem size {xs ys : List Nat} (h : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp h
    have mem : x ∈ ys := sub (by simp)
    have rest : xs ⊆ ys.erase x := by
      intro y hy
      have diff : y ≠ x := by rintro rfl; exact fresh hy
      exact (List.mem_erase_of_ne diff).mpr (sub (List.mem_cons_of_mem _ hy))
    have bound := ih nd rest
    rw [List.length_erase_of_mem mem] at bound
    have pos : ys.length ≠ 0 := by intro zero; simp [List.length_eq_zero_iff.mp zero] at mem
    simp only [List.length_cons]
    omega

theorem cover (cols : Columns) (n d : Nat)
    (width : cols.all (fun c => decide (c.length ≤ d)) = true)
    (picked : Columns) (sub : picked ⊆ cols) (hit : List.range n ⊆ picked.flatten) :
    n ≤ d * picked.length := by
  have upper : ∀ p : Columns, p ⊆ cols → p.flatten.length ≤ d * p.length := by
    intro p
    induction p with
    | nil => simp
    | cons c cs ih =>
      intro inc
      have w : c.length ≤ d := of_decide_eq_true (List.all_eq_true.mp width c (inc (by simp)))
      have rest := ih (fun _ h => inc (List.mem_cons_of_mem _ h))
      simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.mul_succ]
      omega
  have h := size List.nodup_range hit
  rw [List.length_range] at h
  exact Nat.le_trans h (upper _ sub)

theorem pack (cols : Columns) (n d : Nat)
    (width : cols.all (fun c => decide (d ≤ c.length)) = true)
    (picked : Columns) (sub : picked ⊆ cols) (disjoint : picked.flatten.Nodup)
    (inside : picked.flatten ⊆ List.range n) : d * picked.length ≤ n := by
  have lower : ∀ p : Columns, p ⊆ cols → d * p.length ≤ p.flatten.length := by
    intro p
    induction p with
    | nil => simp
    | cons c cs ih =>
      intro inc
      have w : d ≤ c.length := of_decide_eq_true (List.all_eq_true.mp width c (inc (by simp)))
      have rest := ih (fun _ h => inc (List.mem_cons_of_mem _ h))
      simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.mul_succ]
      omega
  have h := size disjoint inside
  rw [List.length_range] at h
  exact Nat.le_trans (lower _ sub) h

end ORProof.Incidence
