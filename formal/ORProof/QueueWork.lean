import ORProof.BoxPolicy

/- Count generated regions and the entries inspected by a full-queue focus.
   These costs are distinct from instruction count and wall time. -/
namespace ORProof.Queue.Work
open Policy

def focuses : Event → Nat
  | .focus _ => 1
  | _ => 0

def selections (es : Trace) := (es.map (fun row => focuses row.2)).sum

/-- A focus materializes the current queue. A replacement removes exactly one parent. -/
def scans : Nat → Trace → Nat
  | _, [] => 0
  | n, (_,e)::es =>
    focuses e * n + scans (n + (added e).length - (changes e).toNat) es

private def Ordered (q : List Region) := ∀ r ∈ q, Well r.box

private theorem size_le_rank {q : List Region} (ok : Ordered q) : q.length ≤ rank q := by
  induction q with
  | nil => exact Nat.le_refl _
  | cons r q ih =>
    have hp := positive (ok r (by simp))
    have ht := ih (fun z hz => ok z (List.mem_cons_of_mem _ hz))
    rw [List.length_cons, show rank (r::q) = weight r.box + rank q by simp [rank]]
    omega

private theorem bindOk {α β : Type} {a : Option α} {f : α → Option β} {b : β} :
    a.bind f = some b ↔ ∃ x, a = some x ∧ f x = some b := by cases a <;> simp

private theorem guardOk {p : Prop} [Decidable p] {x : Unit} :
    (guard p : Option Unit) = some x ↔ p := by cases x; by_cases h : p <;> simp [guard,h]

private theorem replaced {s t : State} {children : List Region} {k w n : Nat}
    (ok : Ordered s.queue) (fresh : Ordered children) (h : replace s children k w n = some t) :
    Ordered t.queue ∧ s.queue.length + children.length = t.queue.length + 1 ∧
    rank t.queue + 1 ≤ rank s.queue := by
  simp [replace, bindOk, guardOk] at h
  obtain ⟨i,_,valid,⟨⟨_,mass⟩,less⟩,rfl⟩ := h
  refine ⟨?_,?_,?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with old | new
    · exact ok r (List.mem_of_mem_eraseIdx old)
    · exact fresh r new
  · simp only [List.length_append,List.length_eraseIdx,if_pos valid]
    omega
  · exact mass.symm ▸ less

private theorem stepWork {lim : Nat} {s t : State} {op : Op} {e : Event}
    (ok : Ordered s.queue) (h : step lim s op e = some t) :
    Ordered t.queue ∧ s.queue.length + (added e).length = t.queue.length + (changes e).toNat ∧
    rank t.queue + (changes e).toNat ≤ rank s.queue := by
  have empty : Ordered [] := by simp [Ordered]
  unfold step at h
  split at h
  · simp [bindOk,guardOk] at h
    obtain ⟨_,rfl⟩ := h
    exact ⟨ok,rfl,Nat.le_refl _⟩
  · simp [bindOk,guardOk] at h
    rcases h with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> exact ⟨ok,rfl,Nat.le_refl _⟩
  · cases prev : s.previous <;> simp [bindOk,guardOk,prev] at h
    · rcases h with ⟨_,(⟨_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩)⟩ <;> exact ⟨ok,rfl,Nat.le_refl _⟩
    · rcases h with ⟨_,(⟨_,_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,_,rfl⟩)⟩ <;> exact ⟨ok,rfl,Nat.le_refl _⟩
  · simp [bindOk,guardOk] at h
    obtain ⟨_,_,_,rfl⟩ := h
    exact ⟨ok,rfl,Nat.le_refl _⟩
  · simp [bindOk,guardOk] at h
    rename_i i children k w
    obtain ⟨p,hp,_,_,_,lo,hi,_,_,boxes,rep⟩ := h
    apply replaced ok _ rep
    simp [State.current,bindOk] at hp
    obtain ⟨_,_,get⟩ := hp
    intro child mem
    have member := List.mem_map_of_mem (f := Region.box) mem
    rw [boxes] at member
    obtain ⟨v,_,eq⟩ := List.mem_map.mp member
    rw [← eq]
    exact splitWell (ok p (List.mem_of_getElem? get)) i v
  · simp [bindOk,guardOk] at h
    obtain ⟨_,_,_,rep⟩ := h
    exact replaced ok empty rep
  · simp [bindOk,guardOk] at h
    obtain ⟨_,_,_,rep⟩ := h
    exact replaced ok empty rep
  · simp [bindOk,guardOk] at h
    obtain ⟨_,_,_,_,rep,he⟩ := h
    have result := replaced ok empty rep
    split at he <;> cases he <;> exact result
  · simp [bindOk,guardOk] at h
    obtain ⟨_,rfl⟩ := h
    exact ⟨ok,rfl,Nat.le_refl _⟩
  · simp [bindOk,guardOk] at h
    obtain ⟨_,rfl⟩ := h
    exact ⟨ok,rfl,Nat.le_refl _⟩
  · contradiction

/-- Valid even for a prefix ending before the next replacement. -/
theorem account {program : List Op} {lim : Nat} {s t : State} {es : Trace}
    (well : ∀ r ∈ s.queue, Well r.box) (h : run program lim s es = some t) :
    s.queue.length + (introduced es).length = t.queue.length + transitions es ∧
    t.queue.length + transitions es ≤ rank s.queue ∧
    scans s.queue.length es ≤ selections es * rank s.queue := by
  induction es generalizing s with
  | nil =>
    simp [run] at h
    subst t
    exact ⟨rfl,size_le_rank well,Nat.zero_le _⟩
  | cons row es ih =>
    rcases row with ⟨pc,e⟩
    simp only [run] at h
    split at h
    · split at h
      · contradiction
      · split at h
        · contradiction
        · next u hu =>
          split at h
          · obtain ⟨ok,balance,drop⟩ := stepWork (s := {s with used := s.used+1}) well hu
            change s.queue.length + (added e).length = u.queue.length + (changes e).toNat at balance
            change rank u.queue + (changes e).toNat ≤ rank s.queue at drop
            obtain ⟨eq,limit,cost⟩ := ih ok h
            rw [show transitions ((pc,e)::es) = (changes e).toNat + transitions es by simp [transitions],
                show introduced ((pc,e)::es) = added e ++ introduced es by simp [introduced],
                List.length_append]
            refine ⟨by omega,by omega,?_⟩
            rw [scans,balance,Nat.add_sub_cancel,
                show selections ((pc,e)::es) = focuses e + selections es by simp [selections],Nat.add_mul]
            exact Nat.add_le_add (Nat.mul_le_mul_left _ (size_le_rank well))
              (Nat.le_trans cost (Nat.mul_le_mul_left _ (by omega)))
          · contradiction
    · contradiction

private theorem selections_le (es : Trace) : selections es ≤ es.length := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons row es ih =>
    rw [show selections (row::es) = focuses row.2 + selections es by simp [selections], List.length_cons]
    have : focuses row.2 ≤ 1 := by cases row.2 <;> simp [focuses]
    omega

/-- Total charges conditional on a bound per interval evaluation. The actual
    interval evaluator and the construction of the initial layout are host code. -/
theorem budget {program : List Op} {lim entry : Nat} {r : Region} {t : State} {es : Trace}
    (well : Well r.box) (h : run program lim (initial r entry) es = some t)
    (charges : List Nat) (count : charges.length = 1 + (introduced es).length)
    (cap : Nat) (each : ∀ x ∈ charges, x ≤ cap) :
    charges.sum + (introduced es).length + scans 1 es + 1 ≤ (cap + 1 + lim) * weight r.box := by
  have valid : ∀ z ∈ (initial r entry).queue, Well z.box := by
    intro z hz
    simp [initial] at hz
    exact hz.symm ▸ well
  obtain ⟨balance,progress,scan⟩ := account valid h
  have root : rank (initial r entry).queue = weight r.box := by simp [initial,rank]
  rw [root] at progress scan
  change 1 + (introduced es).length = _ at balance
  have nodes : 1 + (introduced es).length ≤ weight r.box := by omega
  have size : charges.length ≤ weight r.box := count ▸ nodes
  have capSum : charges.sum ≤ cap * charges.length := by
    clear count size
    induction charges with
    | nil => simp
    | cons a xs ih =>
      have ha := each a (by simp)
      have ht := ih (fun x hx => each x (List.mem_cons_of_mem _ hx))
      rw [List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  have cost := Nat.le_trans capSum (Nat.mul_le_mul_left cap size)
  have time := clock (s := initial r entry) (Nat.zero_le _) h
  have calls := selections_le es
  have focus := Nat.le_trans scan (Nat.mul_le_mul_right (weight r.box)
    (show selections es ≤ lim by omega))
  change scans 1 es ≤ _ at focus
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  omega

open Enclosure

/-- A sufficient test for the entire box, used by short-circuit disjunction. -/
def certain (box : Box) : Test → Bool
  | .truth v => v
  | .le a b => decide ((Enclosure.range box a).2 ≤ (Enclosure.range box b).1)
  | .lt a b => decide ((Enclosure.range box a).2 < (Enclosure.range box b).1)
  | .eq a b =>
    let x := Enclosure.range box a
    let y := Enclosure.range box b
    decide (x.1 = x.2 ∧ x.2 = y.1 ∧ y.1 = y.2)
  | .both a b => certain box a && certain box b
  | .either a b => certain box a || certain box b

/-- Atoms have a fixed charge after specialization of extents and indices.
    Separate constraints (join) are always evaluated, unlike Boolean terms. -/
inductive Charge where
  | atom (test : Test) (units : Nat)
  | both (a b : Charge)
  | either (a b : Charge)
  | join (a b : Charge)

def Charge.predicate : Charge → Test
  | .atom p _ => p
  | .both a b | .join a b => .both a.predicate b.predicate
  | .either a b => .either a.predicate b.predicate

def Charge.units (box : Box) : Charge → Nat
  | .atom _ n => n
  | .both a b => 1 + a.units box + (if possible box a.predicate then b.units box else 0)
  | .either a b => 1 + a.units box + (if certain box a.predicate then 0 else b.units box)
  | .join a b => a.units box + b.units box

def Charge.cap : Charge → Nat
  | .atom _ n => n
  | .both a b | .either a b => 1 + a.cap + b.cap
  | .join a b => a.cap + b.cap

theorem Charge.upper (box : Box) (c : Charge) : c.units box ≤ c.cap := by
  induction c with
  | atom => exact Nat.le_refl _
  | join a b ha hb => exact Nat.add_le_add ha hb
  | _ => simp only [units, cap]; split <;> omega

structure Meter where
  fixed : Nat
  checks : Charge

def Meter.label (m : Meter) (r : Region) := m.fixed + m.checks.units r.box

def Meter.cap (m : Meter) := m.fixed + m.checks.cap

/-- Bound all successful prefixes using the specialized expression, without
    observing the peak interval charge of any particular execution. -/
theorem metered {program : List Op} {lim entry : Nat} {r : Region} {t : State} {es : Trace}
    (well : Well r.box) (h : run program lim (initial r entry) es = some t) (m : Meter) :
    ((r :: introduced es).map m.label).sum + (introduced es).length + scans 1 es + 1 ≤
      (m.cap + 1 + lim) * weight r.box := by
  apply budget well h _ (by simp [Nat.add_comm])
  intro n hn
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hn
  exact Nat.add_le_add_left (m.checks.upper z.box) _

end ORProof.Queue.Work
