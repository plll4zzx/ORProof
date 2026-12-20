import ORProof.Structured
import ORProof.KnapsackLoop

namespace ORProof.TableProgram
open Structured Indexed Knapsack TableLoop
noncomputable section
local infixr:60 " ;;ₛ " => ORProof.Structured.seq

/- Reviewed reference semantics of the flattened dynamic program. Each pc
   names a typed block. The verifier translates the submitted graph afresh,
   then checks definitional equality to this program with the Lean kernel.
   Phase markers are identities in this cost-free semantics. -/
structure Frame where
  stride : Nat := 0
  table : Memory Int := fun _ => 0
  tableSize : Nat := 0
  i : Nat := 0
  c : Nat := 0
  prior : Nat := 0
  cell : Int := 0
  chosen : Vec := fun _ => 0
  chosenSize : Nat := 0
  j : Int := 0
  used : Nat := 0
  k : Int := 0
  room : Int := 0
  answer : Vec := fun _ => 0

set_option linter.unusedVariables false

def pc0 (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  step (fun s => True) id

def pc1 (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  step (fun s => True) (fun s => { s with stride := (W + 1) })

def pc2 (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  step (fun s => True) (fun s => { s with tableSize := ((n + 1) * (W + 1)), table := (fun _ => ((Int.ofNat 0) - (Int.ofNat 0))) })

def pc3 (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  step (fun s => True) (fun s => { s with i := 0 })

def pc4 (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  step (fun s => True) id

def pc6 (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  step (fun s => True) (fun s => { s with c := 0 })

def pc8 (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  step (fun s => True) (fun s => { s with prior := ((s.i * s.stride) + s.c) })

def pc9 (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  step (fun s => (s.prior < s.tableSize)) (fun s => { s with cell := (s.table s.prior) })

def pc11 (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  step (fun s => (s.i < n) ∧ (0 ≤ ((Int.ofNat s.prior) - (Int.ofNat (w s.i)))) ∧ ((Int.toNat ((Int.ofNat s.prior) - (Int.ofNat (w s.i)))) < s.tableSize) ∧ (s.i < n)) (fun s => { s with cell := (max s.cell ((s.table (Int.toNat ((Int.ofNat s.prior) - (Int.ofNat (w s.i))))) + (v s.i))) })

def pc10 (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  branch (fun s => (s.i < n)) (fun s => ((w s.i) ≤ s.c))
    (pc11 n W w v) some

def pc12 (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  step (fun s => ((s.prior + s.stride) < s.tableSize)) (fun s => { s with table := (fun x => if x = (s.prior + s.stride) then s.cell else s.table x), c := (s.c + 1) })

def pc7 (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  loop (fun s => (s.c ≤ s.stride)) (fun s => (s.c ≤ W)) (fun s => ((Int.ofNat s.stride) - (Int.ofNat s.c)))
    (pc8 n W w v ;;ₛ pc9 n W w v ;;ₛ pc10 n W w v ;;ₛ pc12 n W w v)

def pc13 (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  step (fun s => True) (fun s => { s with i := (s.i + 1) })

def pc5 (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  loop (fun s => (s.i ≤ n)) (fun s => (s.i < n)) (fun s => ((Int.ofNat n) - (Int.ofNat s.i)))
    (pc6 n W w v ;;ₛ pc7 n W w v ;;ₛ pc13 n W w v)

def pc14 (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  step (fun s => True) id

def pc15 (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  step (fun s => True) (fun s => { s with chosenSize := n, chosen := (fun _ => 0) })

def pc16 (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  step (fun s => True) (fun s => { s with j := ((Int.ofNat n) - (Int.ofNat 0)) })

def pc17 (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  step (fun s => True) (fun s => { s with used := 0 })

def pc19 (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  step (fun s => True) (fun s => { s with k := (s.j - (Int.ofNat 1)) })

def pc20 (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  step (fun s => True) (fun s => { s with room := ((Int.ofNat W) - (Int.ofNat s.used)) })

def pc22 (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  step (fun s => (0 ≤ s.k) ∧ ((Int.toNat s.k) < s.chosenSize) ∧ (0 ≤ s.k) ∧ ((Int.toNat s.k) < n)) (fun s => { s with chosen := (fun x => if x = (Int.toNat s.k) then 1 else s.chosen x), used := (s.used + (w (Int.toNat s.k))) })

def pc21 (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  branch (fun s => (0 ≤ ((s.k * (Int.ofNat s.stride)) + s.room)) ∧ ((Int.toNat ((s.k * (Int.ofNat s.stride)) + s.room)) < s.tableSize) ∧ (0 ≤ ((s.j * (Int.ofNat s.stride)) + s.room)) ∧ ((Int.toNat ((s.j * (Int.ofNat s.stride)) + s.room)) < s.tableSize)) (fun s => ((s.table (Int.toNat ((s.k * (Int.ofNat s.stride)) + s.room))) < (s.table (Int.toNat ((s.j * (Int.ofNat s.stride)) + s.room)))))
    (pc22 n W w v) some

def pc23 (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  step (fun s => True) (fun s => { s with j := s.k })

def pc18 (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  loop (fun s => ((Int.ofNat 0) ≤ s.j) ∧ (s.j ≤ (Int.ofNat n)) ∧ (s.used ≤ W)) (fun s => ((Int.ofNat 0) < s.j)) (fun s => s.j)
    (pc19 n W w v ;;ₛ pc20 n W w v ;;ₛ pc21 n W w v ;;ₛ pc23 n W w v)

def pc24 (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  step (fun s => True) id

def pc25 (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  step (fun s => (s.used ≤ W)) id

def pc26 (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  step (fun s => (∀ h0 : Nat, h0 < n → (h0 < s.chosenSize) ∧ (h0 < n)) ∧ (((n * s.stride) + W) < s.tableSize) ∧ ((sumI n (fun h0 => ((Int.ofNat (s.chosen h0)) * (v h0)))) = (s.table ((n * s.stride) + W)))) id

def pc27 (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  step (fun s => (s.chosenSize = n)) (fun s => { s with answer := s.chosen })

def program (n W : Nat) (w : Vec) (v : Values) : Code Frame :=
  pc0 n W w v ;;ₛ pc1 n W w v ;;ₛ pc2 n W w v ;;ₛ pc3 n W w v ;;ₛ pc4 n W w v ;;ₛ pc5 n W w v ;;ₛ pc14 n W w v ;;ₛ pc15 n W w v ;;ₛ pc16 n W w v ;;ₛ pc17 n W w v ;;ₛ pc18 n W w v ;;ₛ pc24 n W w v ;;ₛ pc25 n W w v ;;ₛ pc26 n W w v ;;ₛ pc27 n W w v

end
end ORProof.TableProgram
