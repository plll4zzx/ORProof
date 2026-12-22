/- Independent syntactic prediction for this family's score fragment.
   Unsupported shapes have no quotation. The proof must establish that the
   actual evaluation agrees with the prediction for every eligible trial. -/
def forecast (m : Nat) : Term → Option (Nat × Nat)
  | .num _ | .localVar _ => some (0,0)
  | .load _ => some (1,0)
  | .index _ pos => do
    let (r,c) ← forecast m pos
    return (r+1,c)
  | .bin .both _ _ | .bin .either _ _ => none
  | .bin op x y => do
    let (rx,cx) ← forecast m x
    let (ry,cy) ← forecast m y
    let cost := match op with
      | .eq | .lt | .le | .min | .max => 1
      | _ => 0
    return (rx+ry,cx+cost+cy)
  | .sum (.load (.input 0)) body => do
    let (r,c) ← forecast m body
    return (1+m*r,0+m*c)
  | _ => none

def perScore (m : Nat) : Option (Nat × Nat) := do
  let proc ← submitted.procs[0]?
  let block ← proc.blocks[3]?
  let .choose _ _ _ score _ := block.instr | none
  forecast m score

def expected : Prop :=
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
              (k+1)*(2+(m-1))+k*m+q*bc+(q-k),2*k⟩
