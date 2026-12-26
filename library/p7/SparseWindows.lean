/- Domain checks follow increasing column order. Objective entries are
   sparse and descending. Check both present and absent coefficients, and
   require the exact remainder at each window boundary. -/
namespace ORProof.Frame
open ORProof.SparseDual (Row)
open ORProof.SparseBytes
open ORProof.Packed

def domainPrefix (m : Model) (base n i : Nat) :=
  ((List.range n).take i).all (domain m.rows.toArray base)

-- Traverse the suffix once. No kernel reduction of the entire model to an
-- Array is needed to check each lower bound.
private def lowerOK (i : Nat) : Option Row → Bool
  | some [(0,b),(j,a)] => decide (0 ≤ b) && j == i+1 && a == -1
  | _ => false

def domainWindow (rs : List Row) (i : Nat) : Nat → Bool
  | 0 => true
  | k+1 => lowerOK i rs[0]? && domainWindow (rs.drop 2) (i+1) k

private theorem windowAt {rs : List Row} {i k : Nat} (h : domainWindow rs i k)
    (j : Nat) (lt : j < k) : lowerOK (i+j) rs[2*j]? := by
  induction k generalizing rs i j with
  | zero => omega
  | succ k ih =>
    simp only [domainWindow,Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have e := ih h.2 j (by omega)
      rw [List.getElem?_drop,show i+1+j = i+(j+1) by omega,
          show 2+2*j = 2*(j+1) by omega] at e
      exact e

theorem moreDomain (m : Model) (base n i k : Nat)
    (prev : domainPrefix m base n i)
    (step : domainWindow (m.rows.drop (base+2*i)) i k) :
    domainPrefix m base n (i+k) := by
  unfold domainPrefix at *
  rw [List.take_add,List.all_append,prev,Bool.true_and,List.all_eq_true]
  intro v member
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp member
  have lt : j < k := by simp only [List.length_take] at hj; omega
  have e := windowAt step j lt
  rw [List.getElem?_drop,show base+2*i+2*j = base+2*(i+j) by omega] at e
  simp only [List.getElem_take,List.getElem_drop,List.getElem_range,domain,List.getElem?_toArray]
  exact e

theorem closeDomain {m : Model} {base n : Nat} (ok : domainPrefix m base n n) :
    (List.range n).all (domain m.rows.toArray base) := by
  unfold domainPrefix at ok
  rwa [List.take_of_length_le (by simp)] at ok

def priceWindow (ts : List Term) (i : Nat) : Nat → Row → Option Row
  | 0,r => some r
  | k+1,r =>
    if r.head?.map Prod.fst == some (i+k+1) then
      if r.head?.map Prod.snd == some (coeff ts (i+k)) then priceWindow ts i k r.tail
      else none
    else if coeff ts (i+k) == 0 then priceWindow ts i k r else none

theorem morePrices (ts : List Term) (i k : Nat) (r s : Row) (prev : priceMatch ts i s)
    (step : priceWindow ts i k r = some s) : priceMatch ts (i+k) r := by
  induction k generalizing r with
  | zero =>
    simp only [priceWindow,Option.some.injEq] at step
    exact step.symm ▸ prev
  | succ k ih =>
    rw [Nat.add_succ,priceMatch]
    simp only [priceWindow] at step
    split at step
    · rename_i h
      split at step
      · rename_i g
        simp [h,g,ih _ step]
      · contradiction
    · rename_i h
      split at step
      · rename_i g
        simp [h,g,ih _ step]
      · contradiction

def pricesThrough (m : Model) (i : Nat) : Row :=
  m.objective.tail.dropWhile fun t => i < t.1

end ORProof.Frame
