import ORProof.Monitor
import ORProof.TableCorrect

namespace ORProof.Monitor
noncomputable section
variable {S E : Type} {s t : S} {es log : List E}

def cost (price : E → Nat) : List E → Nat
  | [] => 0
  | e::tail => price e + cost price tail

theorem cost_one (xs : List E) : cost (fun _ => 1) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [cost,ih,Nat.add_comm]

theorem seqRun {a b : Program S E} (h : (seq a b).run s es = some (t,log)) :
    ∃ x ys, a.run s es = some (x,ys) ∧ b.run x ys = some (t,log) := by
  change (a.run s es).bind _ = _ at h
  cases r : a.run s es with
  | none => simp [r] at h
  | some pair =>
    obtain ⟨x,ys⟩ := pair
    exact ⟨x,ys,rfl,by simpa [r] using h⟩

theorem atomRun {ok : S → Prop} {valid : DecidablePred ok} {write : S → S} {event : S → S → E}
    (h : (atom ok valid write event).run s es = some (t,log)) :
    t = write s ∧ log = event s (write s) :: es := by
  by_cases good : ok s
  · simp [atom,good] at h
    exact ⟨h.1.symm,h.2.symm⟩
  · simp [atom,good] at h

theorem branchRun {ok test : S → Prop} {valid : DecidablePred ok} {dec : DecidablePred test}
    {event : S → Bool → E} {yes no : Program S E}
    (h : (branch ok valid test dec event yes no).run s es = some (t,log)) :
    (test s ∧ yes.run s (event s true :: es) = some (t,log)) ∨
    (¬test s ∧ no.run s (event s false :: es) = some (t,log)) := by
  by_cases good : ok s
  · by_cases go : test s
    · exact .inl ⟨go,by simpa [branch,good,go] using h⟩
    · exact .inr ⟨go,by simpa [branch,good,go] using h⟩
  · simp [branch,good] at h

/-- A loop's running account increases by the price of each true guard and
    body. The final false guard is charged once, including on empty runs. -/
theorem balance {ok test : S → Prop} {valid : DecidablePred ok} {dec : DecidablePred test}
    {rank : S → Int} {event : S → Bool → Int → E} {body : Program S E}
    (price : E → Nat) (tick : Nat) (inv : S → Prop) (account : S → Nat)
    (guardPrice : ∀ x b r, price (event x b r) = tick)
    (advance : ∀ x before y after, inv x → test x →
      body.run x before = some (y,after) →
      inv y ∧ cost price after + account x + tick = cost price before + account y)
    (init : inv s) (ran : (loop ok valid test dec rank event body).run s es = some (t,log)) :
    inv t ∧ ok t ∧ ¬test t ∧ cost price log + account s = cost price es + account t + tick := by
  suffices ∀ fuel x xs, inv x →
      walk ok valid test dec rank event body fuel x xs = some (t,log) →
      inv t ∧ ok t ∧ ¬test t ∧ cost price log + account x = cost price xs + account t + tick from
    this _ s es init ran
  intro fuel
  induction fuel with
  | zero => simp [walk]
  | succ k ih =>
    intro x xs hx h
    simp only [walk] at h
    split at h
    · rename_i good
      split at h
      · rename_i go
        cases hb : body.run x (event x true (rank x) :: xs) with
        | none => simp [hb] at h
        | some pair =>
          obtain ⟨y,ys⟩ := pair
          simp only [hb,Option.some_bind] at h
          split at h
          · obtain ⟨hy,a⟩ := advance _ _ _ _ hx go hb
            obtain ⟨last,safe,done,b⟩ := ih _ _ hy h
            simp only [cost,guardPrice] at a
            exact ⟨last,safe,done,by omega⟩
          · contradiction
      · rename_i done
        cases Option.some.inj h
        exact ⟨hx,good.1,done,by simp only [cost,guardPrice]; omega⟩
    · contradiction

end
end ORProof.Monitor

namespace ORProof.TableWork
open Indexed Knapsack Monitor TableProgram

abbrev Log := List (List Int)
abbrev Price := Nat → Nat

def bill (p : Price) (row : List Int) := p (row.headD (-1)).toNat

def cell (p : Price) := p 7 + p 8 + p 9 + p 10 + p 12
def back (p : Price) := p 18 + p 19 + p 20 + p 21 + p 23
def fits (w : Vec) (W i : Nat) := sumN i (fun j => W+1 - w j)

def columns (p : Price) (w : Vec) (i c : Nat) :=
  c * cell p + (c - w i) * p 11

def rows (p : Price) (w : Vec) (W i : Nat) :=
  i * (p 5 + p 6 + p 7 + p 13 + (W+1) * cell p) + fits w W i * p 11

def recovery (p : Price) (n : Nat) (s : Frame) :=
  (n - s.j.toNat) * back p + sumN n s.chosen * p 22

/-- An arbitrary nonnegative price per block. All-ones counts instructions,
    an indicator isolates a single operation or a whole phase. -/
def charge (p : Price) (n W : Nat) (w x : Vec) :=
  p 0 + p 1 + p 2 + p 3 + p 4 + rows p w W n + p 5 +
  p 14 + p 15 + p 16 + p 17 + n * back p + sumN n x * p 22 + p 18 +
  p 24 + p 25 + p 26 + p 27

def steps (n W : Nat) (w x : Vec) :=
  15 + 9*n + 5*(n*(W+1)) + fits w W n + sumN n x

def bound (n W : Nat) := 15 + 10*n + 6*(n*(W+1))

theorem selected {n k : Nat} {x : Vec} (hk : k < n) (empty : x k = 0) :
    sumN n (fun j => if j = k then 1 else x j) = sumN n x + 1 := by
  have eq : (fun j => if j = k then 1 else x j) =
      (fun j => x j + (if j = k then 1 else 0)) := by
    funext j
    by_cases h : j = k <;> simp [h,empty]
  rw [eq,sumAdd,sumOne k 1 hk]

theorem constant (n k : Nat) : sumN n (fun _ => k) = n*k := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp only [sumN,ih,Nat.succ_mul]

theorem upper {n W : Nat} {w x : Vec} (feas : feasible w n W x) :
    steps n W w x ≤ bound n W := by
  have a : fits w W n ≤ n*(W+1) := by
    rw [← constant]
    exact sumMono (fun _ _ => Nat.sub_le _ _)
  have b : sumN n x ≤ n := by
    have h := sumMono (n := n) (v := x) (w := fun _ => 1) (fun i hi => Nat.le_of_lt_succ (feas.1 i hi))
    simpa [constant] using h
  unfold steps bound
  omega

theorem ones (n W : Nat) (w x : Vec) :
    charge (fun _ => 1) n W w x = steps n W w x := by
  simp only [charge,steps,rows,cell,back,Nat.mul_add,Nat.mul_one]
  omega

def spanCost (lo hi : Nat) (log : Log) :=
  cost (bill fun pc => if lo ≤ pc ∧ pc < hi then 1 else 0) log

structure Counts (n W : Nat) (w x : Vec) (log : Log) : Prop where
  exactCost : ∀ p, cost (bill p) log = charge p n W w x
  size : log.length = steps n W w x
  worst : log.length ≤ bound n W
  setup : spanCost 0 4 log = 4
  fill : spanCost 4 14 log = 2 + 4*n + 5*(n*(W+1)) + fits w W n
  restore : spanCost 14 24 log = 5 + 5*n + sumN n x
  check : spanCost 24 28 log = 4
  tests : spanCost 10 11 log = n*(W+1)
  updates : spanCost 11 12 log = fits w W n
  writes : spanCost 12 13 log = n*(W+1)
  picks : spanCost 22 23 log = sumN n x

theorem account {n W : Nat} {w x : Vec} {log : Log}
    (valid : feasible w n W x)
    (prices : ∀ p, cost (bill p) log = charge p n W w x) :
    Counts n W w x log := by
  have size := prices (fun _ => 1)
  rw [ones] at size
  change cost (fun _ => 1) log = _ at size
  rw [cost_one] at size
  refine ⟨prices,size,size ▸ upper valid,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    unfold spanCost
    rw [prices]
    simp [charge,rows,cell,back,Nat.mul_add,Nat.mul_succ] <;> omega

def Measured (logged : Nat → Nat → Vec → Values → Program Frame (List Int))
    (plain : Nat → Nat → Vec → Values → Structured.Code Frame) : Prop :=
  ∀ n W w v, ∃ t log, (logged n W w v).run {} [] = some (t,log) ∧
    plain n W w v {} = some t ∧ feasible w n W t.answer ∧
    (∀ y, feasible w n W y → value v n y ≤ value v n t.answer) ∧
    Counts n W w t.answer log

theorem unitValue (n : Nat) (x : Vec) : value (fun _ => 1) n x = (sumN n x : Int) := by
  unfold value
  induction n with
  | zero => simp [sumI,sumN]
  | succ n ih => rw [sumI,sumN,ih]; simp

/-- Every input size attains the bound. Zero weights enable every fill
    branch, and unit profits force the optimum to select every item. -/
theorem sharp {logged plain} (h : Measured logged plain) (n W : Nat) :
    ∃ t log, (logged n W (fun _ => 0) (fun _ => 1)).run {} [] = some (t,log) ∧
      log.length = bound n W := by
  obtain ⟨t,log,ran,_,_,optimal,counts⟩ := h n W (fun _ => 0) (fun _ => 1)
  have best := optimal (fun _ => 1) (by simp [feasible,weight,sumZero])
  simp only [unitValue,constant,Nat.mul_one] at best
  refine ⟨t,log,ran,Nat.le_antisymm counts.worst ?_⟩
  rw [counts.size]
  simp only [steps,fits,Nat.sub_zero,constant,bound]
  omega

end ORProof.TableWork
