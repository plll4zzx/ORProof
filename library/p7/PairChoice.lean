/- Relate sparse pairs to the original two-vector optimization problem.
   Competitors are arbitrary natural vectors satisfying the count equations. -/
namespace ORProof.PairChoice
open Indexed FamilySource GridSearch

def one (i : Nat) : Vec := fun j => if j = i then 1 else 0
def noneChosen : Vec := fun _ => 0
def cells (n : Nat) (x : Vec) := List.ofFn fun i : Fin n => Int.ofNat (x i.val)
def weight (n : Nat) (w x : Vec) := sumN n fun i => w i * x i
def reward (n : Nat) (v : Nat → Int) (x : Vec) := sumI n fun i => v i * (x i : Int)

variable {n m i : Nat} {x : Vec}

theorem cellsZero : cells n noneChosen = List.replicate n 0 := by
  apply List.ext_getElem <;> simp [cells,noneChosen]

theorem cellsOne : cells n (one i) = (List.replicate n 0).set i 1 := by
  apply List.ext_getElem
  · simp [cells]
  · intro k hk _
    by_cases e : k = i <;> simp [cells,one,List.getElem_set,e,Ne.symm]

theorem empty (w : Vec) (v : Nat → Int) (zero : sumN n x = 0) :
    weight n w x = 0 ∧ reward n v x = 0 := by
  unfold weight reward
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [sumN] at zero
    obtain ⟨h,q⟩ := ih (by omega)
    simp [sumN,sumI,h,q,show x n = 0 by omega]

theorem singleton (w : Vec) (v : Nat → Int) (unit : sumN n x = 1) :
    ∃ i, i < n ∧ weight n w x = w i ∧ reward n v x = v i := by
  induction n with
  | zero => simp [sumN] at unit
  | succ n ih =>
    rw [sumN] at unit
    by_cases z : x n = 0
    · obtain ⟨i,hi,h,q⟩ := ih (by omega)
      refine ⟨i,by omega,?_⟩
      unfold weight reward at *
      simp [sumN,sumI,h,q,z]
    · obtain ⟨h,q⟩ := empty (n := n) (x := x) w v (by omega)
      refine ⟨n,by omega,?_⟩
      unfold weight reward at *
      simp [sumN,sumI,h,q,show x n = 1 by omega]

theorem select (w : Vec) (v : Nat → Int) (hi : i < n) :
    weight n w (one i) = w i ∧ reward n v (one i) = v i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : i = n
    · subst i
      have z : sumN n (one n) = 0 :=
        (sumCongr (w := noneChosen) (fun j hj => if_neg (Nat.ne_of_lt hj))).trans (sumZero n)
      obtain ⟨h,q⟩ := empty w v z
      unfold weight reward at *
      rw [sumN,sumI,h,q]
      simp [one]
    · obtain ⟨h,q⟩ := ih (by omega)
      unfold weight reward at *
      rw [sumN,sumI,h,q]
      simp [one,Ne.symm eq]

structure Data where
  m : Nat
  n : Nat
  cost : Vec
  left : Nat → Int
  right : Nat → Int
  limit : Vec

def Data.grid (d : Data) : Grid :=
  ⟨d.n,d.m,fun i j => d.cost i ≤ d.limit j,fun i j => d.left i + d.right j⟩

def Valid (d : Data) (x y : Vec) :=
  (∀ i, i < d.n → 0 ≤ x i ∧ x i ≤ 1) ∧ (∀ j, j < d.m → 0 ≤ y j ∧ y j ≤ 1) ∧
  sumN d.n x ≤ 1 ∧ sumN d.n x = sumN d.m y ∧ weight d.n d.cost x ≤ weight d.m d.limit y

def value (d : Data) (x y : Vec) := reward d.n d.left x + reward d.m d.right y

def Outcome (d : Data) (ys : List (List Int)) :=
  ∃ x y, ys = [cells d.n x,cells d.m y] ∧ Valid d x y ∧
    ∀ a b, Valid d a b → value d a b ≤ value d x y

variable {d : Data} {u : Pick}

theorem globalBound (best : Best d.grid (d.n*d.m) u) {a b : Vec}
    (legal : Valid d a b) : value d a b ≤ u.gain := by
  obtain ⟨_,_,le,eq,ok⟩ := legal
  unfold value
  by_cases z : sumN d.n a = 0
  · rw [(empty d.cost d.left z).2,(empty d.limit d.right (eq ▸ z : sumN d.m b = 0)).2]
    exact best.1
  · obtain ⟨i,hi,w,v⟩ := singleton (n := d.n) (x := a) d.cost d.left (by omega)
    obtain ⟨j,hj,c,r⟩ := singleton (n := d.m) (x := b) d.limit d.right (by omega)
    rw [w,c] at ok
    rw [v,r]
    exact best.2.2 i j hi hj (bound (g := d.grid) hi hj) ok

theorem decline (best : Best d.grid (d.n*d.m) u) (h : u.gain ≤ 0) :
    Outcome d [List.replicate d.n 0,List.replicate d.m 0] := by
  obtain ⟨a,b⟩ := empty d.cost d.left (sumZero d.n)
  obtain ⟨c,e⟩ := empty d.limit d.right (sumZero d.m)
  refine ⟨noneChosen,noneChosen,by rw [cellsZero,cellsZero],?_,?_⟩
  · unfold Valid noneChosen
    simp [sumZero,a,c]
  · intro x y legal
    apply Int.le_trans (globalBound best legal)
    unfold value noneChosen
    simpa [b,e] using h

theorem accept (best : Best d.grid (d.n*d.m) u) (h : 0 < u.gain) :
    Outcome d [(List.replicate d.n 0).set u.row 1,(List.replicate d.m 0).set u.col 1] := by
  obtain ⟨hi,hj,_,ok,hit⟩ := best.2.1 h
  obtain ⟨w,v⟩ := select d.cost d.left (show u.row < d.n from hi)
  obtain ⟨c,r⟩ := select d.limit d.right (show u.col < d.m from hj)
  refine ⟨one u.row,one u.col,by rw [cellsOne,cellsOne],?_,?_⟩
  · have oneLe : ∀ i j, 0 ≤ one i j ∧ one i j ≤ 1 := by intros; unfold one; split <;> omega
    refine ⟨fun i _ => oneLe _ i,fun j _ => oneLe _ j,?_,?_,?_⟩
    · exact Nat.le_of_eq (sumOne _ 1 hi)
    · exact (sumOne _ 1 hi).trans (sumOne _ 1 hj).symm
    · rw [w,c]; exact ok
  · intro x y legal
    unfold value
    rw [v,r,show d.left u.row + d.right u.col = u.gain from hit]
    exact globalBound best legal

end ORProof.PairChoice

run_cmd ORProof.audit `ORProof.PairChoice.cellsZero
run_cmd ORProof.audit `ORProof.PairChoice.cellsOne
run_cmd ORProof.audit `ORProof.PairChoice.empty
run_cmd ORProof.audit `ORProof.PairChoice.singleton
run_cmd ORProof.audit `ORProof.PairChoice.select
run_cmd ORProof.audit `ORProof.PairChoice.globalBound
run_cmd ORProof.audit `ORProof.PairChoice.decline
run_cmd ORProof.audit `ORProof.PairChoice.accept
