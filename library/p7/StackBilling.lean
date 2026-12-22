namespace ORProof.AllActions
open StackMachine

def Rated (a : Eval Int) (cost : Bill) := ∃ x, Measured a x cost

def combine (op : Op) (l r : Bill) : Bill :=
  ⟨l.reads+r.reads,l.comparisons + (match op with
    | .eq | .lt | .le | .min | .max => 1
    | _ => 0) + r.comparisons⟩

variable {p : Program} {f : Frame} {env : List Int} {a b : Term} {l r : Bill}

theorem ratedBin {op : Op} (eager : op ≠ .both ∧ op ≠ .either)
    (left : Rated (evalTerm p f none env a) l) (right : Rated (evalTerm p f none env b) r) :
    Rated (evalTerm p f none env (.bin op a b)) (combine op l r) := by
  obtain ⟨x,left⟩ := left
  obtain ⟨y,right⟩ := right
  refine ⟨binary op x y,?_⟩
  intro w
  obtain ⟨u,h,hr,hc⟩ := left w
  cases op <;> try solve | simp at eager
  all_goals
    simp only [evalTerm,bind,StateT.bind,h,Option.bind,pure,StateT.pure]
    first
    | obtain ⟨v,e,er,ec⟩ := right u
      rw [e]
      exact ⟨v,rfl,by simp [er,hr,combine,Nat.add_assoc],by simp [ec,hc,combine,Nat.add_assoc]⟩
    | let t := {u with counts := {u.counts with comparisons := u.counts.comparisons+1}}
      obtain ⟨v,e,er,ec⟩ := right t
      have step : modifyCounts (fun c => {c with comparisons := c.comparisons+1}) u =
          some ((),t) := rfl
      rw [step]
      simp only [Option.bind,e]
      exact ⟨v,rfl,by simp [er,t,hr,combine,Nat.add_assoc],by simp [ec,t,hc,combine,Nat.add_assoc]⟩

theorem ratedFold (act : Nat → Eval Int) (n : Nat)
    (body : ∀ i, i < n → Rated (act i) r) :
    Rated ((List.range n).foldlM (fun s i => do return s + (← act i)) 0)
      ⟨n*r.reads,n*r.comparisons⟩ := by
  induction n with
  | zero => exact ⟨0,fun w => ⟨w,rfl,by simp,by simp⟩⟩
  | succ n ih =>
    obtain ⟨x,c⟩ := ih (fun i h => body i (by omega))
    obtain ⟨y,b⟩ := body n (by omega)
    refine ⟨x+y,?_⟩
    intro w
    obtain ⟨u,e,er,ec⟩ := c w
    obtain ⟨v,h,hr,hc⟩ := b u
    refine ⟨v,?_,by simp [hr,er,Nat.succ_mul,Nat.add_assoc],by simp [hc,ec,Nat.succ_mul,Nat.add_assoc]⟩
    simp only [bind,StateT.bind,pure,StateT.pure] at e
    simp [List.range_succ,List.foldlM_append,bind,StateT.bind,e,h,pure,StateT.pure]

theorem ratedSum {n : Nat} (length : Measured (evalTerm p f none env a) (↑n) l)
    (body : ∀ i, i < n → Rated (evalTerm p f none (↑i::env) b) r) :
    Rated (evalTerm p f none env (.sum a b))
      ⟨l.reads+n*r.reads,l.comparisons+n*r.comparisons⟩ := by
  obtain ⟨x,c⟩ := ratedFold (fun i => evalTerm p f none (↑i::env) b) n body
  refine ⟨x,?_⟩
  intro w
  obtain ⟨u,e,er,ec⟩ := length w
  obtain ⟨v,h,hr,hc⟩ := c u
  refine ⟨v,?_,by simp [hr,er,Nat.add_assoc],by simp [hc,ec,Nat.add_assoc]⟩
  simp only [evalTerm,bind,StateT.bind,e,Option.bind,guard,Int.ofNat_nonneg,↓reduceIte,pure,StateT.pure]
  exact h

theorem ratedNum (x : Int) : Rated (evalTerm p f none env (.num x)) ⟨0,0⟩ :=
  ⟨x,fun w => ⟨w,rfl,rfl,rfl⟩⟩

end ORProof.AllActions
run_cmd ORProof.audit `ORProof.AllActions.ratedBin
run_cmd ORProof.audit `ORProof.AllActions.ratedFold
run_cmd ORProof.audit `ORProof.AllActions.ratedSum
run_cmd ORProof.audit `ORProof.AllActions.ratedNum
