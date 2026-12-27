/- The machine consumes exactly the coefficients of the decoded MPS, with
   equalities expanded into both directions and all column bounds retained. -/
namespace ORProof.SparseMachine
open ORProof.StackMachine ORProof.SparseDual ORProof.SparseBytes

def coefficient (r : Row) (i : Nat) : Int :=
  dot (fun j => if j = i then 1 else 0) r

def dense (n : Nat) (r : Row) : Cell :=
  (List.range n).map fun j => coefficient r (j+1)

def inputs (m : Model) : List Cell :=
  let n := m.names.length
  let count := m.rows.length
  [[coefficient m.objective 0], [Int.ofNat count], [Int.ofNat n], [Int.ofNat (count*n)],
   m.rows.flatMap (dense n), m.rows.map (fun r => -coefficient r 0), dense n m.objective]

def Linked (m : Model) (p : Program) (observed : Report) (xs : Cell) : Prop :=
  p.inputs = inputs m ∧ Certified p observed ∧
    ∀ r, Certified p r → r = observed ∧ r.answer = [xs]

theorem connect {m : Model} {p : Program} {observed : Report} {xs : Cell}
    (data : p.inputs = inputs m) (ran : Certified p observed)
    (answer : observed.answer = [xs]) : Linked m p observed xs := by
  refine ⟨data,ran,?_⟩
  intro r h
  have e := unique h ran
  exact ⟨e,by rw [e,answer]⟩

end ORProof.SparseMachine
