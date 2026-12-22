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

/-- Counter deltas for one successor. Work spent on the other actions is
    included even if the caller selects just one edge. -/
def MenuCharge (n : Nat) (ok : Nat → Bool) (l : Bill) (g r : Nat → Bill) (s t : State) :=
  t.account.total.reads = s.account.total.reads + l.reads + totalFee Bill.reads ok g r n ∧
  t.account.total.comparisons = s.account.total.comparisons + l.comparisons +
    totalFee Bill.comparisons ok g r n + (((List.range n).filter ok).length - 1)

private theorem paid {s t : State} {frame : Frame} {rest : List Frame} {w : Work}
    (valid : Valid p s) (step : charge (back s frame rest) w = some t)
    (rd : w.counts.reads = 0 + l.reads + totalFee Bill.reads ok g r n)
    (cmp : w.counts.comparisons = 0 + l.comparisons + totalFee Bill.comparisons ok g r n +
      (((List.range n).filter ok).length - 1)) : MenuCharge n ok l g r s t := by
  have hit : s.account.phases[s.phase]? = some (s.account.phases.get ⟨s.phase,valid.1⟩) := by
    simp [show s.phase < s.account.phases.length from valid.1]
  simp only [back,charge,hit,bind,Option.bind,pure,Option.some.injEq] at step
  rw [← step]
  simp only [MenuCharge,Counts.plus]
  constructor <;> omega

private theorem mapEdges (fn : Nat → Option Edge) (edge : Nat → Edge)
    (eq : ∀ i, fn i = some (edge i)) (xs : List Nat) :
    xs.mapM fn = some (xs.map edge) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.mapM_cons,eq,ih]

/-- The edge list is ordered, without duplication. Each child inherits the
    entire scan charge once, independently of its position in that list. -/
theorem liveView {s : State} {rest : List Frame} {proc : Proc} {bl : Block} {fallback : Bool}
    (pc : At p f proc bl) (inst : bl.instr = .choose slot size test score fallback)
    (stack : s.stack = f :: rest) (valid : Valid p s)
    (rules : Pricing p f slot size test score n ok price l g r)
    (live : ∃ i, i < n ∧ ok i = true) :
    ∃ i event, ∃ next : Nat → State, First n (fun j => ok j = true) price i ∧
      (∀ all : Bool, view p all s = some (.inr
        ((if all then (List.range n).filter ok else [i]).map fun a =>
          (⟨event,some ⟨(List.range n).filter ok,some i,some a,false⟩⟩,next a)))) ∧
      ∀ a, a < n → ok a = true → (next a).stack = picked f bl.next slot a :: rest ∧ Valid p (next a) ∧
        MenuCharge n ok l g r s (next a) := by
  obtain ⟨a,ha,ga⟩ := live
  obtain ⟨i,win⟩ := LocalRange.select n (fun j => ok j = true) price ⟨a,by omega,ga⟩
  obtain ⟨m,w,read,order,_,best,rd,cmp⟩ := preferredMenu rules (startWork f rest)
  have found := (best i (price i)).mpr ⟨rfl,win⟩
  have hit : i ∈ m.choices := by
    rw [← List.mem_reverse,order,List.mem_filter,List.mem_range]
    exact ⟨by have := win.1; omega,win.2.1⟩
  let u := {w with counts := {w.counts with writes := w.counts.writes+1}}
  let child := fun a => back s (picked f bl.next slot a) rest
  have each (a) := charged (p := p) (s := child a) valid u
  let next := fun a => Classical.choose (each a)
  have done (a) : charge (child a) u = some (next a) ∧
      (next a).stack = (child a).stack ∧ Valid p (next a) := Classical.choose_spec (each a)
  refine ⟨i,w.event,next,win,?_,?_⟩
  · intro all
    let fn : Nat → Option Edge := fun a => do
      let t ← charge (child a) u
      return (⟨w.event,some ⟨m.choices.reverse,some i,some a,false⟩⟩,t)
    let edge : Nat → Edge := fun a =>
      (⟨w.event,some ⟨(List.range n).filter ok,some i,some a,false⟩⟩,next a)
    have eq : ∀ a, fn a = some (edge a) := by
      intro a
      simp only [fn,edge,(done a).1,bind,Option.bind,pure,order]
    have edges := mapEdges fn edge eq (if all then m.choices.reverse else [i])
    simp [startWork] at read
    simp [view,stack,pc.1,pc.2,inst,read,found,guard,hit]
    change (((if all then m.choices.reverse else [i]).mapM fn).bind
      fun es => some (Sum.inr es : Node)) = _
    rw [edges,order]
    rfl
  · intro a _ _
    refine ⟨(done a).2.1,(done a).2.2,?_⟩
    apply paid (frame := picked f bl.next slot a) (rest := rest) valid (done a).1 rd
    rw [← order,List.length_reverse]
    exact cmp

/-- Failure to find a legal choice is distinct from exhausting the budget.
    Only the declared alternative can continue, with the original slot. -/
theorem emptyView {s : State} {rest : List Frame} {proc : Proc} {bl : Block} {fallback : Bool}
    (pc : At p f proc bl) (inst : bl.instr = .choose slot size test score fallback)
    (stack : s.stack = f :: rest) (valid : Valid p s)
    (rules : Pricing p f slot size test score n ok price l g r)
    (empty : ∀ i, i < n → ok i = false) :
    (fallback = false → ∀ all, view p all s = none) ∧
    (fallback = true → ∃ event t,
      (∀ all, view p all s = some (.inr [(⟨event,some ⟨[],none,none,true⟩⟩,t)])) ∧
      t.stack = {f with pc := bl.alt} :: rest ∧ Valid p t ∧ MenuCharge n ok l g r s t) := by
  obtain ⟨m,w,read,order,best,_,rd,cmp⟩ := preferredMenu rules (startWork f rest)
  have missing := best.mpr empty
  have nil : (List.range n).filter ok = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j hj
    obtain ⟨a,b⟩ := List.mem_filter.mp hj
    simp [empty j (List.mem_range.mp a)] at b
  have no : m.choices = [] := by simpa [nil] using order
  obtain ⟨t,c,st,vt⟩ := charged (p := p) (s := back s {f with pc := bl.alt} rest) valid w
  simp [startWork] at read
  constructor
  · intro off all
    simp [view,stack,pc.1,pc.2,inst,read,missing,off,guard]
  · intro on
    refine ⟨w.event,t,?_,st,vt,paid valid c rd ?_⟩
    · intro all
      simp [view,stack,pc.1,pc.2,inst,read,missing,on,no,guard,c]
    · rw [← order,List.length_reverse]
      exact cmp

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
  obtain ⟨i,event,next,win,edges,facts⟩ := liveView pc inst stack valid rules live
  have frame := facts i (by have := win.1; omega) win.2.1
  exact ⟨i,event,next i,win,edges false,frame.1,frame.2.1⟩

end ORProof.AllActions

run_cmd ORProof.audit `ORProof.AllActions.measuredAnd
run_cmd ORProof.audit `ORProof.AllActions.pricedPrefix
run_cmd ORProof.audit `ORProof.AllActions.preferredMenu
run_cmd ORProof.audit `ORProof.AllActions.liveView
run_cmd ORProof.audit `ORProof.AllActions.emptyView
run_cmd ORProof.audit `ORProof.AllActions.fixedChoice
