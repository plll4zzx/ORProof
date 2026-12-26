/- Domain checks follow increasing column order. Objective entries are
   sparse and descending. Check both present and absent coefficients, and
   require the exact remainder at each window boundary. -/
namespace ORProof.Frame
open ORProof.SparseDual (Row)
open ORProof.SparseBytes
open ORProof.Packed

def domainPrefix (m : Model) (base n i : Nat) :=
  ((List.range n).take i).all (domain m.rows.toArray base)

theorem moreDomain (m : Model) (base n i k : Nat)
    (prev : domainPrefix m base n i)
    (step : (((List.range n).drop i).take k).all (domain m.rows.toArray base)) :
    domainPrefix m base n (i+k) := by
  unfold domainPrefix at *
  rw [List.take_add,List.all_append,prev,step]
  rfl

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
