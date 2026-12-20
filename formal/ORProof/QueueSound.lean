import ORProof.Queue

/- The representation invariant of the ordered queue. Local facts about prices,
   emptiness and witnesses are supplied by the model, not by the branch policy. -/
namespace ORProof.Queue

variable {X : Type} {c : X → Int} {root : X → Prop} {coords : X → List Int}

structure Annotated (c : X → Int) (root : X → Prop) (coords : X → List Int) (r : Region) : Prop where
  price : ∀ x, root x → contains r.box (coords x) = true → r.empty = false ∧ r.dual ≤ c x
  leaf : free r.box = [] → r.empty = false →
    ∃ x, root x ∧ coords x = r.box.map Prod.fst ∧ c x = r.dual

structure Invariant (c : X → Int) (root : X → Prop) (coords : X → List Int)
    (q : List Region) (b : Best) : Prop where
  labels : ∀ r ∈ q, Annotated c root coords r
  witness : ∀ xs v, b = some (xs,v) → ∃ x, root x ∧ coords x = xs ∧ c x = v
  cover : ∀ x, root x → live q (coords x) = true ∨ improves b (c x) = false

def added : Event → List Region
  | .split _ children _ _ => children
  | _ => []

def introduced (es : Trace) := es.flatMap (fun e => added e.2)

def changes (e : Event) : Bool :=
  match e with
  | .split .. | .visit .. | .exclude .. | .prune .. => true
  | _ => false

/- No dimension, split axis, coordinate sign or queue position is fixed. -/
theorem splitContains {b : Box} {xs : List Int} {i : Nat} {lo hi : Int}
    (inside : contains b xs = true) (axis : b[i]? = some (lo,hi)) :
    ∃ v ∈ Frontier.valuesIn lo hi, contains (b.set i (v,v)) xs = true := by
  induction b generalizing xs i with
  | nil => simp at axis
  | cons p rest ih =>
    cases xs with
    | nil => simp [contains] at inside
    | cons x tail =>
      have decomp : ∀ (p : Int × Int) (b : Box),
          contains (p :: b) (x :: tail) = true ↔
            (p.1 ≤ x ∧ x ≤ p.2) ∧ contains b tail = true := by
        intros
        simp [contains, and_left_comm, and_assoc, and_comm]
      obtain ⟨hx, ht⟩ := (decomp _ _).mp inside
      cases i with
      | zero =>
        simp at axis
        subst p
        exact ⟨x, (Frontier.exactRange _ _ _).mpr hx, (decomp _ _).mpr ⟨⟨Int.le_refl _, Int.le_refl _⟩, ht⟩⟩
      | succ i =>
        obtain ⟨v,hv,h⟩ := ih ht (i := i) (by simpa using axis)
        exact ⟨v,hv,(decomp _ _).mpr ⟨hx,h⟩⟩

private theorem bindOk {α β : Type} {a : Option α} {f : α → Option β} {b : β} :
    a.bind f = some b ↔ ∃ x, a = some x ∧ f x = some b := by cases a <;> simp
private theorem guardOk {p : Prop} [Decidable p] {x : Unit} :
    (guard p : Option Unit) = some x ↔ p := by cases x; by_cases h : p <;> simp [guard,h]

private theorem removal {s t : State} {r : Region} {children : List Region} {k w n : Nat}
    (atFocus : s.current = some r) (h : replace s children k w n = some t) :
    r ∈ s.queue ∧ t.best = s.best ∧ rank t.queue < rank s.queue ∧
    (∀ z ∈ t.queue, z ∈ s.queue ∨ z ∈ children) ∧
    (∀ z ∈ children, z ∈ t.queue) ∧
    (∀ z ∈ s.queue, z ∈ t.queue ∨ z = r) := by
  simp [replace, bindOk, guardOk] at h
  obtain ⟨i,hi,_,⟨⟨_,mass⟩,less⟩,rfl⟩ := h
  have chosen : s.queue[i]? = some r := by simpa [State.current, hi] using atFocus
  refine ⟨List.mem_of_getElem? chosen, rfl, mass.symm ▸ less, ?_, ?_, ?_⟩
  · intro z hz
    exact (List.mem_append.mp hz).imp_left List.mem_of_mem_eraseIdx
  · exact fun z hz => List.mem_append.mpr (.inr hz)
  · intro z hz
    obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp hz
    by_cases ji : j = i
    · subst j
      obtain ⟨_,eq'⟩ := List.getElem?_eq_some_iff.mp chosen
      exact .inr (eq.symm.trans eq')
    · exact .inl (List.mem_append.mpr (.inl (List.mem_eraseIdx_iff_getElem.mpr ⟨j,hj,ji,eq⟩)))

private theorem dominates {b : Best} {v w : Int}
    (loss : improves b v = false) (le : v ≤ w) : improves b w = false := by
  cases b <;> simp [improves] at *
  omega

private theorem update {s t : State} {r : Region} {children : List Region} {k w n : Nat}
    {best : Best} (inv : Invariant c root coords s.queue s.best)
    (atFocus : s.current = some r) (h : replace s children k w n = some t)
    (new : ∀ z ∈ children, Annotated c root coords z)
    (witness : ∀ xs v, best = some (xs,v) → ∃ x, root x ∧ coords x = xs ∧ c x = v)
    (better : ∀ v, improves s.best v = false → improves best v = false)
    (discharge : ∀ x, root x → contains r.box (coords x) = true →
      live children (coords x) = true ∨ improves best (c x) = false) :
    Invariant c root coords t.queue best ∧ rank t.queue < rank s.queue := by
  obtain ⟨_,_,less,sub,add,old⟩ := removal atFocus h
  refine ⟨⟨fun z hz => (sub z hz).elim (inv.labels z) (new z), witness, ?_⟩,less⟩
  intro x hx
  rcases inv.cover x hx with liveX | beaten
  · obtain ⟨z,hz,hc⟩ := List.any_eq_true.mp liveX
    rcases old z hz with stays | rfl
    · exact .inl (List.any_eq_true.mpr ⟨z,stays,hc⟩)
    · rcases discharge x hx hc with child | beaten
      · obtain ⟨y,hy,inside⟩ := List.any_eq_true.mp child
        exact .inl (List.any_eq_true.mpr ⟨y,add y hy,inside⟩)
      · exact .inr beaten
  · exact .inr (better _ beaten)

theorem stepPreserves {s t : State} {lim : Nat} {op : Op} {e : Event}
    (inv : Invariant c root coords s.queue s.best)
    (labels : ∀ r ∈ added e, Annotated c root coords r)
    (h : step lim s op e = some t) :
    Invariant c root coords t.queue t.best ∧ rank t.queue + (changes e).toNat ≤ rank s.queue := by
  unfold step at h
  split at h
  · simp [bindOk,guardOk] at h
    obtain ⟨_,rfl⟩ := h
    exact ⟨inv,Nat.le_refl _⟩
  · simp [bindOk,guardOk] at h
    rcases h with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> exact ⟨inv,Nat.le_refl _⟩
  · cases prev : s.previous <;> simp [bindOk,guardOk,prev] at h
    · rcases h with ⟨_,(⟨_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩)⟩ <;> exact ⟨inv,Nat.le_refl _⟩
    · rcases h with ⟨_,(⟨_,_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,_,rfl⟩)⟩ <;> exact ⟨inv,Nat.le_refl _⟩
  · simp [bindOk,guardOk] at h
    obtain ⟨_,_,_,rfl⟩ := h
    exact ⟨inv,Nat.le_refl _⟩
  · simp [bindOk,guardOk] at h
    rename_i i children k w
    obtain ⟨p,hp,_,_,_,lo,hi,axis,_,boxes,rep⟩ := h
    rw [(removal hp rep).2.1]
    refine update inv hp rep labels inv.witness (fun _ h => h) ?_
    intro x _ inside
    obtain ⟨v,hv,hc⟩ := splitContains inside axis
    have mem := List.mem_map_of_mem (f := fun v => p.box.set i (v,v)) hv
    rw [← boxes] at mem
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp mem
    exact .inl (List.any_eq_true.mpr ⟨z,hz,eq.symm ▸ hc⟩)
  · simp [bindOk,guardOk] at h
    obtain ⟨p,hp,empty,rep⟩ := h
    obtain ⟨mem,eq,_⟩ := removal hp rep
    rw [eq]
    refine update inv hp rep labels inv.witness (fun _ h => h) ?_
    intro x hx inside
    have := ((inv.labels p mem).price x hx inside).1
    simp [empty] at this
  · simp [bindOk,guardOk] at h
    obtain ⟨p,hp,cut,rep⟩ := h
    obtain ⟨mem,eq,_⟩ := removal hp rep
    rw [eq]
    refine update inv hp rep labels inv.witness (fun _ h => h) ?_
    intro x hx inside
    exact .inr (dominates cut ((inv.labels p mem).price x hx inside).2)
  · simp [bindOk,guardOk] at h
    obtain ⟨p,hp,leaf,u,rep,he⟩ := h
    obtain ⟨mem,eq,_⟩ := removal hp rep
    have ann := inv.labels p mem
    split at he
    · next win =>
      cases he
      refine update (t := u) inv hp rep labels ?_ ?_ ?_
      · intro xs v h
        cases h
        exact ann.leaf leaf win.1
      · intro v prior
        have less := win.2
        cases hb : s.best <;> simp [hb,improves] at prior less ⊢
        omega
      · intro x hx inside
        exact .inr (by simpa [improves] using (ann.price x hx inside).2)
    · next lose =>
      cases he
      rw [eq]
      refine update inv hp rep labels inv.witness (fun _ h => h) ?_
      intro x hx inside
      obtain ⟨nonempty, price⟩ := ann.price x hx inside
      exact .inr (dominates (Bool.eq_false_iff.mpr (fun better => lose ⟨nonempty,better⟩)) price)
  · simp [bindOk,guardOk] at h
    obtain ⟨_,rfl⟩ := h
    exact ⟨inv,Nat.le_refl _⟩
  · simp [bindOk,guardOk] at h
    obtain ⟨_,rfl⟩ := h
    exact ⟨inv,Nat.le_refl _⟩
  · contradiction

def transitions (es : Trace) : Nat :=
  (es.map (fun row => (changes row.2).toNat)).sum

theorem runPreserves {code : List Op} {lim : Nat} {s t : State} {es : Trace}
    (inv : Invariant c root coords s.queue s.best)
    (labels : ∀ r ∈ introduced es, Annotated c root coords r)
    (h : run code lim s es = some t) :
    Invariant c root coords t.queue t.best ∧ rank t.queue + transitions es ≤ rank s.queue := by
  induction es generalizing s with
  | nil =>
    simp [run] at h
    subst t
    exact ⟨inv,Nat.le_refl _⟩
  | cons row es ih =>
    rcases row with ⟨pc,e⟩
    have splitLabels : introduced ((pc,e) :: es) = added e ++ introduced es := by
      simp [introduced]
    rw [splitLabels] at labels
    simp only [run] at h
    split at h
    · split at h
      · contradiction
      · split at h
        · contradiction
        · next u hu =>
          split at h
          · obtain ⟨mid,less⟩ := stepPreserves (s := {s with used := s.used+1}) inv
              (fun r hr => labels r (List.mem_append.mpr (.inl hr))) hu
            obtain ⟨last,rest⟩ := ih mid (fun r hr => labels r (List.mem_append.mpr (.inr hr))) h
            refine ⟨last, ?_⟩
            change rank u.queue + (changes e).toNat ≤ rank s.queue at less
            rw [show transitions ((pc,e) :: es) = (changes e).toNat + transitions es by
              simp [transitions]]
            omega
          · contradiction
    · contradiction

theorem fromRoot {code : List Op} {lim entry : Nat} {r : Region} {t : State} {es : Trace}
    (domain : ∀ x, root x → contains r.box (coords x) = true)
    (labels : ∀ a ∈ r :: introduced es, Annotated c root coords a)
    (h : run code lim (initial r entry) es = some t) :
    Invariant c root coords t.queue t.best ∧ rank t.queue + transitions es ≤ rank [r] := by
  apply runPreserves _ (fun a ha => labels a (List.mem_cons_of_mem _ ha)) h
  refine ⟨?_, by simp [initial], ?_⟩
  · intro a ha
    simp [initial] at ha
    exact labels a (by simp [ha])
  · exact fun x hx => .inl (by simp [initial,live,domain x hx])

theorem Invariant.safe {s : State} {best : Option X}
    (inv : Invariant c root coords s.queue s.best)
    (mapped : s.best = best.map (fun p => (coords p,c p)))
    (witness : ∀ p, best = some p → root p) :
    Frontier.Safe c root (Active root coords s) best := by
  refine ⟨witness, ?_⟩
  intro x hx
  rcases inv.cover x hx with h | h
  · exact .inl ⟨hx,h⟩
  · rw [mapped] at h
    cases best with
    | none => contradiction
    | some p => exact .inr ⟨p,rfl,by simpa [improves] using h⟩

private theorem foldPrice {q : List Region} {a : Option Int} {l : Int}
    (h : q.foldl (fun v r => some (min (v.getD r.dual) r.dual)) a = some l) :
    (∀ v, a = some v → l ≤ v) ∧ ∀ r ∈ q, l ≤ r.dual := by
  induction q generalizing a with
  | nil =>
    simp at h
    simp [h]
  | cons r q ih =>
    obtain ⟨first, rest⟩ := ih (a := some (min (a.getD r.dual) r.dual)) h
    have le := first _ rfl
    refine ⟨?_, ?_⟩
    · intro v hv
      subst a
      exact Int.le_trans le (Int.min_le_left _ _)
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | mem
      · exact Int.le_trans le (Int.min_le_right _ _)
      · exact rest z mem

theorem Invariant.bound {q : List Region} {b : Best} {l : Int}
    (inv : Invariant c root coords q b) (price : lower q b = some l) :
    Regions.Bound c root l := by
  obtain ⟨best,prices⟩ := foldPrice price
  intro x hx
  rcases inv.cover x hx with h | h
  · obtain ⟨r,hr,inside⟩ := List.any_eq_true.mp h
    exact Int.le_trans (prices r hr) ((inv.labels r hr).price x hx inside).2
  · cases b with
    | none => contradiction
    | some p => exact Int.le_trans (best _ rfl) (by simpa [improves] using h)

theorem Invariant.empty {q : List Region} {b : Best}
    (inv : Invariant c root coords q b) (noQueue : q = []) (noBest : b = none) :
    Regions.Empty root := by
  intro x hx
  have := inv.cover x hx
  simp [noQueue,noBest,live,improves] at this

theorem Invariant.closed {s : State} {lim : Nat}
    (inv : Invariant c root coords s.queue s.best)
    (done : test s lim .closed = some true) :
    match s.best with
    | none => Regions.Empty root
    | some (xs,v) => ∃ x, root x ∧ coords x = xs ∧ c x = v ∧ Regions.Bound c root v := by
  have closed : ∀ x, root x → improves s.best (c x) = false := by
    intro x hx
    rcases inv.cover x hx with h | h
    · obtain ⟨r,hr,inside⟩ := List.any_eq_true.mp h
      simp [test,List.all_eq_true] at done
      exact dominates (done r hr) ((inv.labels r hr).price x hx inside).2
    · exact h
  cases eq : s.best with
  | none =>
    intro x hx
    have := closed x hx
    simp [eq,improves] at this
  | some pair =>
    obtain ⟨xs,v⟩ := pair
    obtain ⟨x,hx,co,cost⟩ := inv.witness xs v eq
    exact ⟨x,hx,co,cost,fun y hy => by simpa [eq,improves] using closed y hy⟩

theorem Invariant.paused {s : State} {best : Option X} {l : Int}
    (inv : Invariant c root coords s.queue s.best)
    (stop : s.stopped = some true) (pending : 0 < rank s.queue)
    (mapped : s.best = best.map (fun p => (coords p,c p)))
    (price : lower s.queue s.best = some l)
    (witness : ∀ p, best = some p → root p) :
    s.stopped = some true ∧ 0 < rank s.queue ∧
    s.best = best.map (fun p => (coords p,c p)) ∧ lower s.queue s.best = some l ∧
    Frontier.Correct c root True (.partialBound best (Active root coords s) l) :=
  ⟨stop, pending, mapped, price, trivial, inv.safe mapped witness, inv.bound price⟩

end ORProof.Queue
