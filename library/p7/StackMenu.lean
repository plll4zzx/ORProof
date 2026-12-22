namespace ORProof.AllActions
open StackMachine StackPaths Segment

/-- Reads and comparisons during evaluation, before the choice is committed. -/
structure Bill where
  reads : Nat
  comparisons : Nat

def Measured (a : Eval Int) (x : Int) (cost : Bill) : Prop :=
  ∀ w, ∃ u, a w = some (x,u) ∧ u.counts.reads = w.counts.reads + cost.reads ∧
    u.counts.comparisons = w.counts.comparisons + cost.comparisons

def trial (f : Frame) (slot i : Nat) : Frame :=
  {f with locals := f.locals.set slot (some [↑i])}

structure Scan (p : Program) (f : Frame) (slot : Nat) (size test score : Term)
    (n : Nat) (legal : Nat → Prop) (limit guardCost rankCost : Bill) : Prop where
  room : slot < f.locals.length
  extent : Measured (value p f size) (↑n) limit
  guardAt : ∀ i, i < n → ∃ x, Measured (value p (trial f slot i) test) x guardCost ∧
    (x ≠ 0 ↔ legal i)
  scoreAt : ∀ i, i < n → legal i → ∃ x, Measured (value p (trial f slot i) score) x rankCost

def ExactMenu (legal : Nat → Prop) (n : Nat) (m : Menu) : Prop :=
  (∀ a, a ∈ m.choices ↔ a < n ∧ legal a) ∧
  m.choices.Nodup ∧ match m.best with
  | none => m.choices = []
  | some (i,_) => i ∈ m.choices

def Billed (g r : Bill) (k : Nat) (m : Menu) (start stop : Work) : Prop :=
  stop.counts.reads = start.counts.reads + k*g.reads + m.choices.length*r.reads ∧
  stop.counts.comparisons = start.counts.comparisons + k*g.comparisons +
    m.choices.length*r.comparisons + (m.choices.length - 1)

variable {p : Program} {f : Frame} {slot n : Nat} {size test score : Term}
  {legal : Nat → Prop} {l g r : Bill}

/-- One iteration of the actual menu fold. No assumption about which score wins. -/
def attempt (p : Program) (f : Frame) (slot : Nat) (test score : Term)
    (m : Menu) (i : Nat) : Eval Menu := do
  let frame := {f with locals := ← put f.locals slot [i]}
  if (← value p frame test) == 0 then return m
  let cost ← value p frame score
  let best ← match m.best with
    | none => pure (i,cost)
    | some a => do
      modifyCounts fun c => {c with comparisons := c.comparisons+1}
      pure (if cost < a.2 then (i,cost) else a)
  return ⟨i :: m.choices, some best⟩

private theorem insert {k : Nat} {m : Menu} {winner : Nat × Int}
    (old : ExactMenu legal k m) (ok : legal k) (won : winner.1 = k ∨ winner.1 ∈ m.choices) :
    ExactMenu legal (k+1) ⟨k::m.choices,some winner⟩ := by
  constructor
  · intro a
    simp only [List.mem_cons,old.1]
    by_cases e : a = k
    · simp [e,ok]
    · have h : a < k + 1 ↔ a < k := by omega
      simp [e,h]
  · exact ⟨List.nodup_cons.mpr ⟨by simp [old.1],old.2.1⟩,List.mem_cons.mpr won⟩

theorem scanPrefix (rules : Scan p f slot size test score n legal l g r)
    (w : Work) (k : Nat) (bound : k ≤ n) :
    ∃ m u, (List.range k).foldlM (attempt p f slot test score) ({} : Menu) w = some (m,u) ∧
      ExactMenu legal k m ∧ Billed g r k m w u := by
  induction k with
  | zero => exact ⟨{},w,rfl,⟨by simp,.nil,rfl⟩,by simp [Billed]⟩
  | succ k ih =>
    obtain ⟨m,u,steps,old,bill⟩ := ih (by omega)
    obtain ⟨x,cost,iff⟩ := rules.guardAt k bound
    obtain ⟨v,cond,reads,comps⟩ := cost u
    have putOk : put f.locals slot [↑k] u =
        some (f.locals.set slot (some [↑k]),u) := by
      simp [put,guard,rules.room,bind,StateT.bind,pure,StateT.pure]
    rw [List.range_succ,List.foldlM_append]
    simp only [bind,StateT.bind,steps,Option.bind,List.foldlM_cons,List.foldlM_nil,pure,StateT.pure]
    unfold trial at cond
    by_cases zero : x = 0
    · have no : ¬ legal k := fun h => (iff.mpr h) zero
      refine ⟨m,v,?_,⟨?_,old.2⟩,?_⟩
      · simp [attempt,bind,StateT.bind,putOk,cond,zero,pure,StateT.pure]
      · intro a
        rw [old.1]
        by_cases e : a = k
        · simp [e,no]
        · rw [show a < k+1 ↔ a < k by omega]
      · simp only [Billed,Nat.succ_mul] at bill ⊢
        omega
    have ok := iff.mp zero
    obtain ⟨y,price⟩ := rules.scoreAt k bound ok
    obtain ⟨z,rank,rs,cs⟩ := price v
    unfold trial at rank
    have present := old.2.2
    cases h : m.best with
    | none =>
      rw [h] at present
      refine ⟨⟨k::m.choices,some (k,y)⟩,z,?_,insert old ok (.inl rfl),?_⟩
      · simp [attempt,bind,StateT.bind,putOk,cond,zero,rank,h,pure,StateT.pure]
      · simp only [Billed,present,List.length_cons,List.length_nil,Nat.succ_mul,Nat.zero_mul] at bill ⊢
        omega
    | some a =>
      rw [h] at present
      have len := List.length_pos_of_mem (show a.1 ∈ m.choices from present)
      let win := if y < a.2 then (k,y) else a
      let out := {z with counts := {z.counts with comparisons := z.counts.comparisons+1}}
      refine ⟨⟨k::m.choices,some win⟩,out,?_,insert old ok ?_,?_⟩
      · simp [attempt,bind,StateT.bind,putOk,cond,zero,rank,h,pure,StateT.pure,modifyCounts,modify]
        rfl
      · unfold win
        split
        · exact .inl rfl
        · exact .inr present
      · simp only [Billed,out,List.length_cons,Nat.succ_mul] at bill ⊢
        omega

theorem inspect (rules : Scan p f slot size test score n legal l g r) (w : Work) :
    ∃ m u, menu p f slot size test score w = some (m,u) ∧ ExactMenu legal n m ∧
      u.counts.reads = w.counts.reads + l.reads + n*g.reads + m.choices.length*r.reads ∧
      u.counts.comparisons = w.counts.comparisons + l.comparisons + n*g.comparisons +
        m.choices.length*r.comparisons + (m.choices.length - 1) := by
  obtain ⟨v,h,reads,comps⟩ := rules.extent w
  obtain ⟨m,u,steps,exactMenu,bill⟩ := scanPrefix rules v n (Nat.le_refl _)
  refine ⟨m,u,?_,exactMenu,?_⟩
  · simp only [menu,bind,StateT.bind,h,Option.bind,guard,Int.ofNat_nonneg,
      ↓reduceIte,pure,StateT.pure]
    exact steps
  · rw [← reads,← comps]
    exact bill

theorem enabled (rules : Scan p f slot size test score n legal l g r)
    (live : ∃ i, i < n ∧ legal i) (w : Work) :
    ∃ m u best cost, menu p f slot size test score w = some (m,u) ∧
      m.best = some (best,cost) ∧ (best < n ∧ legal best) ∧
      ∀ i, i ∈ m.choices ↔ i < n ∧ legal i := by
  obtain ⟨m,u,h,ex,_⟩ := inspect rules w
  have ok := ex.2.2
  cases b : m.best with
  | none =>
    rw [b] at ok
    obtain ⟨i,hi⟩ := live
    have hit := (ex.1 i).mpr hi
    simp [show m.choices = [] from ok] at hit
  | some a =>
    rw [b] at ok
    exact ⟨m,u,a.1,a.2,h,b,(ex.1 a.1).mp ok,ex.1⟩

/-- Removing actions needs a progress proof even when every retained action
    is already known to be safe. -/
theorem restrictChoice {proc : Proc} {bl : Block} {fallback : Bool}
    {post : List Cell → Prop} {allowed : Nat → Prop}
    (pc : At p f proc bl) (inst : bl.instr = .choose slot size test score fallback)
    (rules : Scan p f slot size test score n legal l g r)
    (live : ∃ i, i < n ∧ legal i) (subset : ∀ i, i < n → legal i → allowed i)
    (tail : ∀ i, allowed i → From p (picked f bl.next slot i) post) : From p f post :=
  choose (fun i => i < n ∧ legal i) pc inst (enabled rules live _)
    (fun i h => tail i (subset i h.1 h.2))

/-- An empty menu takes the declared alternative, without writing the slot. -/
theorem fallback {proc : Proc} {bl : Block} {post : List Cell → Prop}
    (pc : At p f proc bl) (inst : bl.instr = .choose slot size test score true)
    (rules : Scan p f slot size test score n legal l g r)
    (empty : ∀ i, i < n → ¬ legal i)
    (tail : From p {f with pc := bl.alt} post) : From p f post := by
  intro s stack ok
  obtain ⟨m,u,read,ex,_⟩ := inspect rules (startWork f [])
  have none : ∀ i, i ∉ m.choices := fun i h =>
    let a := (ex.1 i).mp h
    empty i a.1 a.2
  have best : m.best = Option.none := by
    have valid := ex.2.2
    cases h : m.best with
    | none => rfl
    | some a => rw [h] at valid; exact False.elim (none a.1 valid)
  have nil : m.choices = [] := by
    have valid := ex.2.2
    rw [best] at valid
    exact valid
  obtain ⟨t,c,st,vt⟩ := charged (p := p) (s := back s {f with pc := bl.alt} []) ok u
  apply fork (es := [(⟨u.event,some ⟨[],Option.none,Option.none,true⟩⟩,t)])
  · simp [startWork] at read
    simp [view,stack,pc.1,pc.2,inst,read,best,nil,c,guard]
  · simp
  · simpa using tail t st vt

end ORProof.AllActions

run_cmd ORProof.audit `ORProof.AllActions.scanPrefix
run_cmd ORProof.audit `ORProof.AllActions.inspect
run_cmd ORProof.audit `ORProof.AllActions.enabled
run_cmd ORProof.audit `ORProof.AllActions.restrictChoice
run_cmd ORProof.audit `ORProof.AllActions.fallback
