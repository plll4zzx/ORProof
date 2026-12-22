import ORProof.LocalRange

namespace ORProof.AllActions
open StackMachine StackPaths LocalRange

/-- Costs may depend on the trial index and the current frame. The rank is
    evaluated only when the guard succeeds. -/
structure Pricing (p : Program) (f : Frame) (slot : Nat) (size test score : Term)
    (n : Nat) (ok : Nat → Bool) (price : Nat → Int) (limit : Bill) (g r : Nat → Bill) : Prop where
  room : slot < f.locals.length
  extent : Measured (value p f size) (↑n) limit
  guardAt : ∀ i, i < n → ∃ x, Measured (value p (trial f slot i) test) x (g i) ∧
    (x ≠ 0 ↔ ok i = true)
  scoreAt : ∀ i, i < n → ok i = true → Measured (value p (trial f slot i) score) (price i) (r i)

def totalFee (field : Bill → Nat) (ok : Nat → Bool) (g r : Nat → Bill) (k : Nat) :=
  ((List.range k).map fun i => field (g i) + if ok i then field (r i) else 0).sum

private theorem nextFee (field : Bill → Nat) (ok : Nat → Bool) (g r : Nat → Bill) (k : Nat) :
    totalFee field ok g r (k+1) = totalFee field ok g r k +
      (field (g k) + if ok k then field (r k) else 0) := by
  have last (xs : List Nat) (x : Nat) : (xs ++ [x]).sum = xs.sum + x := by
    induction xs with
    | nil => simp
    | cons _ _ ih => simp [ih,Nat.add_assoc]
  simp [totalFee,List.range_succ,last]

def Winner (ok : Nat → Bool) (price : Nat → Int) (k : Nat) : Option (Nat × Int) → Prop
  | none => ∀ i, i < k → ok i = false
  | some (a,v) => v = price a ∧ First k (fun i => ok i = true) price a

variable {p : Program} {f : Frame} {slot n : Nat} {size test score : Term}
  {ok : Nat → Bool} {price : Nat → Int} {l : Bill} {g r : Nat → Bill} {k : Nat}

/-- Short-circuit evaluation prices the right operand only on live branches. -/
theorem measuredAnd {a b : Term} {x y : Int} {ca cb : Bill}
    (left : Measured (value p f a) x ca)
    (right : x ≠ 0 → Measured (value p f b) y cb) :
    Measured (value p f (.bin .both a b)) (if x = 0 then 0 else binary .both x y)
      (if x = 0 then ca else ⟨ca.reads+cb.reads,ca.comparisons+cb.comparisons⟩) := by
  intro w
  obtain ⟨u,h,rd,cmp⟩ := left w
  unfold value at h ⊢
  by_cases empty : x = 0
  · refine ⟨u,?_,by simpa [empty],by simpa [empty]⟩
    simp [evalTerm,bind,StateT.bind,h,empty,pure,StateT.pure]
  · obtain ⟨v,e,reads,cm⟩ := right empty u
    unfold value at e
    refine ⟨v,?_,by simp [empty,reads,rd,Nat.add_assoc],by simp [empty,cm,cmp,Nat.add_assoc]⟩
    simp [evalTerm,bind,StateT.bind,h,empty,e,pure,StateT.pure]

private theorem skipPrice {b} (old : Winner ok price k b) (no : ok k = false) :
    Winner ok price (k+1) b := by
  match b with
  | none =>
    intro j hj
    by_cases h : j = k
    · exact h ▸ no
    · exact old j (by omega)
  | some (i,v) =>
    obtain ⟨e,hi,gi,best⟩ := old
    refine ⟨e,by omega,gi,?_⟩
    intro j hj gj
    have : j ≠ k := by rintro rfl; simp [no] at gj
    exact best j (by omega) gj

private theorem firstPrice (old : Winner ok price k none) (yes : ok k = true) :
    Winner ok price (k+1) (some (k,price k)) := by
  refine ⟨rfl,by omega,yes,?_⟩
  intro j hj gj
  by_cases h : j = k
  · exact .inr ⟨by rw [h], by omega⟩
  · simp [old j (by omega)] at gj

private theorem updatePrice {a} (old : Winner ok price k (some a)) (yes : ok k = true) :
    Winner ok price (k+1) (some (if price k < a.2 then (k,price k) else a)) := by
  obtain ⟨i,v⟩ := a
  obtain ⟨e,hi,gi,best⟩ := old
  change v = price i at e
  simp only
  split
  · refine ⟨rfl,by omega,yes,?_⟩
    intro j hj gj
    by_cases h : j = k
    · exact .inr ⟨by rw [h],by omega⟩
    have := best j (by omega) gj
    omega
  · refine ⟨e,by omega,gi,?_⟩
    intro j hj gj
    by_cases h : j = k
    · subst j; omega
    exact best j (by omega) gj

structure PricedPrefix (ok : Nat → Bool) (price : Nat → Int) (g r : Nat → Bill)
    (k : Nat) (m : Menu) (w u : Work) : Prop where
  order : m.choices.reverse = (List.range k).filter ok
  best : Winner ok price k m.best
  reads : u.counts.reads = w.counts.reads + totalFee Bill.reads ok g r k
  comparisons : u.counts.comparisons = w.counts.comparisons +
    totalFee Bill.comparisons ok g r k + (m.choices.length - 1)

theorem pricedPrefix (rules : Pricing p f slot size test score n ok price l g r)
    (w : Work) (k : Nat) (bound : k ≤ n) :
    ∃ m u, (List.range k).foldlM (attempt p f slot test score) ({} : Menu) w = some (m,u) ∧
      PricedPrefix ok price g r k m w u := by
  induction k with
  | zero => exact ⟨{},w,rfl,rfl,fun i h => by omega,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨m,u,steps,order,old,rd,cm⟩ := ih (by omega)
    obtain ⟨x,cost,iff⟩ := rules.guardAt k bound
    obtain ⟨v,cond,reads,comps⟩ := cost u
    have putOk : put f.locals slot [↑k] u =
        some (f.locals.set slot (some [↑k]),u) := by
      simp [put,guard,rules.room,bind,StateT.bind,pure,StateT.pure]
    rw [List.range_succ,List.foldlM_append]
    simp only [bind,StateT.bind,steps,Option.bind,List.foldlM_cons,List.foldlM_nil,pure,StateT.pure]
    unfold trial at cond
    by_cases zero : x = 0
    · have no : ok k = false := by simpa [zero] using iff.symm
      refine ⟨m,v,?_,?_,skipPrice old no,?_,?_⟩
      · simp [attempt,bind,StateT.bind,putOk,cond,zero,pure,StateT.pure]
      · simp [List.range_succ,no,order]
      · simp [nextFee,no]; omega
      · simp [nextFee,no]; omega
    have yes := iff.mp zero
    obtain ⟨z,rank,rs,cs⟩ := rules.scoreAt k bound yes v
    unfold trial at rank
    cases h : m.best with
    | none =>
      rw [h] at old
      have nil : m.choices = [] := by
        have h0 : (List.range k).filter ok = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro j hj
          obtain ⟨a,b⟩ := List.mem_filter.mp hj
          simp [old j (List.mem_range.mp a)] at b
        simpa [h0] using order
      refine ⟨⟨k::m.choices,some (k,price k)⟩,z,?_,?_,firstPrice old yes,?_,?_⟩
      · simp [attempt,bind,StateT.bind,putOk,cond,zero,rank,h,pure,StateT.pure]
      · simp [List.range_succ,yes,order]
      · simp [nextFee,yes]; omega
      · simp [nextFee,yes,nil] at cm ⊢; omega
    | some a =>
      rw [h] at old
      have len : 0 < m.choices.length := by
        have mem : a.1 ∈ m.choices.reverse := by
          rw [order,List.mem_filter,List.mem_range]
          exact ⟨by have := old.2.1; omega,old.2.2.1⟩
        exact List.length_pos_of_mem (List.mem_reverse.mp mem)
      let win := if price k < a.2 then (k,price k) else a
      let out := {z with counts := {z.counts with comparisons := z.counts.comparisons+1}}
      refine ⟨⟨k::m.choices,some win⟩,out,?_,?_,updatePrice old yes,?_,?_⟩
      · simp [attempt,bind,StateT.bind,putOk,cond,zero,rank,h,pure,StateT.pure,modifyCounts,modify]
        rfl
      · simp [List.range_succ,yes,order]
      · simp [out,nextFee,yes]; omega
      · simp [out,nextFee,yes]; omega

theorem preferredMenu (rules : Pricing p f slot size test score n ok price l g r) (w : Work) :
    ∃ m u, menu p f slot size test score w = some (m,u) ∧
      m.choices.reverse = (List.range n).filter ok ∧
      (m.best = none ↔ ∀ i, i < n → ok i = false) ∧
      (∀ i v, m.best = some (i,v) ↔ v = price i ∧ First n (fun j => ok j = true) price i) ∧
      u.counts.reads = w.counts.reads + l.reads + totalFee Bill.reads ok g r n ∧
      u.counts.comparisons = w.counts.comparisons + l.comparisons +
        totalFee Bill.comparisons ok g r n + (m.choices.length - 1) := by
  obtain ⟨v,h,reads,cm⟩ := rules.extent w
  obtain ⟨m,u,steps,order,best,rd,cmp⟩ := pricedPrefix rules v n (Nat.le_refl _)
  refine ⟨m,u,?_,order,?_,?_,by omega,by omega⟩
  · simp only [menu,bind,StateT.bind,h,Option.bind,guard,Int.ofNat_nonneg,
      ↓reduceIte,pure,StateT.pure]
    exact steps
  · constructor
    · intro e; rw [e] at best; exact best
    · intro empty
      cases e : m.best with
      | none => rfl
      | some a =>
        rw [e] at best
        have hi := best.2.1
        have := empty a.1 (by omega)
        have aok := best.2.2.1
        simp [this] at aok
  · intro i value
    constructor
    · intro e; rw [e] at best; exact best
    · rintro ⟨rfl,win⟩
      cases e : m.best with
      | none =>
        rw [e] at best
        have hi := win.1
        have a := win.2.1
        simp [best i (by omega)] at a
      | some a =>
        rw [e] at best
        have eq := LocalRange.unique best.2 win
        exact congrArg some (Prod.ext eq (best.1.trans (congrArg price eq)))

open Segment

/-- In fixed mode the actual machine commits exactly the preferred edge.
    The event, the updated slot and the rule all use the same index. -/
theorem fixedChoice {s : State} {rest : List Frame} {proc : Proc} {bl : Block} {fallback : Bool}
    (pc : At p f proc bl) (inst : bl.instr = .choose slot size test score fallback)
    (stack : s.stack = f :: rest) (valid : Valid p s)
    (rules : Pricing p f slot size test score n ok price l g r)
    (live : ∃ i, i < n ∧ ok i = true) :
    ∃ i event t, First n (fun j => ok j = true) price i ∧
      view p false s = some (.inr [(⟨event,some ⟨(List.range n).filter ok,some i,some i,false⟩⟩,t)]) ∧
      t.stack = picked f bl.next slot i :: rest ∧ Valid p t := by
  obtain ⟨a,ha,ga⟩ := live
  obtain ⟨i,win⟩ := LocalRange.select n (fun j => ok j = true) price ⟨a,by omega,ga⟩
  obtain ⟨m,w,read,order,_,best,_⟩ := preferredMenu rules (startWork f rest)
  have found := (best i (price i)).mpr ⟨rfl,win⟩
  have hit : i ∈ m.choices := by
    rw [← List.mem_reverse,order,List.mem_filter,List.mem_range]
    exact ⟨by have := win.1; omega,win.2.1⟩
  let u := {w with counts := {w.counts with writes := w.counts.writes+1}}
  obtain ⟨t,c,st,vt⟩ := charged (p := p) (s := back s (picked f bl.next slot i) rest) valid u
  refine ⟨i,w.event,t,win,?_,st,vt⟩
  simp [startWork] at read
  unfold picked at c
  simp [view,stack,pc.1,pc.2,inst,read,found,guard,hit,List.mapM_cons]
  simp [u] at c
  simp [c,order]

end ORProof.AllActions

run_cmd ORProof.audit `ORProof.AllActions.measuredAnd
run_cmd ORProof.audit `ORProof.AllActions.pricedPrefix
run_cmd ORProof.audit `ORProof.AllActions.preferredMenu
run_cmd ORProof.audit `ORProof.AllActions.fixedChoice
