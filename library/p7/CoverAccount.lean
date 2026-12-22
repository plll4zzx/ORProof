namespace ORProof.CoverStack
open StackMachine

theorem scoreForecast (g : Matching.Graph) :
    perScore g.m = some ((pricing g).val.reads,(pricing g).val.comparisons) := by
  rfl

theorem contract :
  ∀ (m n : Nat) (left right : Nat → Nat),
    (∀ i, i < m → left i < right i) → (∀ i, i < m → right i < n) →
    let machine : Program :=
      ⟨[[↑m],[↑n],List.ofFn (fun i : Fin m => ↑(left i.val)),
        List.ofFn (fun i : Fin m => ↑(right i.val))],submitted.procs⟩
    ∃ startState br bc, start machine = some startState ∧ perScore m = some (br,bc) ∧
      (∃ depth, StackPaths.Closed machine true depth startState) ∧
      ∀ r, StackPaths.Walk machine true startState r →
        let k := (r.events.filter fun e => e.pick.isSome).length
        let q := (r.events.map fun e => (e.pick.map fun pick => pick.allowed.length).getD 0).sum
        2*k ≤ n ∧ k ≤ q ∧ q ≤ k*m ∧ r.events.length = 3*k+4 ∧
          r.account.total =
            ⟨3*k+4,2+(k+1)*(5+2*n+4*m)+k*(5+6*m)+q*br,n+1+3*k,
              (k+1)*(2+(m-1))+k*m+q*bc+(q-k),2*k⟩ := by
  intro m n left right distinct valid
  let g : Matching.Graph := ⟨n,m,left,right,distinct,valid⟩
  rw [layout]
  obtain ⟨init,total⟩ := pricedCover g submittedPrice (pricing g).property
  refine ⟨initial,_,_,init,scoreForecast g,total.1,?_⟩
  intro r walk
  have charged := measuredCover g submittedPrice (pricing g).property walk
  obtain ⟨k,q⟩ := countEvents r.events
  rw [k,q] at charged
  exact charged

end ORProof.CoverStack
run_cmd ORProof.audit `ORProof.CoverStack.scoreForecast
run_cmd ORProof.audit `ORProof.CoverStack.contract
