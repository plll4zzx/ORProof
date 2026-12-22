import ORProof.Policy

namespace ORProof.Queue.Policy
open Enclosure

variable {m : Model} {lim : Nat} {s t u : State} {op : Op} {e f : Event}

private theorem bindOk {α β : Type} {a : Option α} {f : α → Option β} {b : β} :
    a.bind f = some b ↔ ∃ x, a = some x ∧ f x = some b := by cases a <;> simp
private theorem guardOk {p : Prop} [Decidable p] {x : Unit} :
    (guard p : Option Unit) = some x ↔ p := by cases x; by_cases h : p <;> simp [guard,h]

private theorem reconstruct {rs : List Region}
    (exact : ∀ r ∈ rs, r = m.annotate r.box) :
    rs = (rs.map Region.box).map m.annotate := by
  rw [List.map_map]
  conv => lhs; rw [← List.map_id rs]
  exact List.map_congr_left exact

private theorem shape {rs : List Region} {k w n : Nat}
    (h : replace s rs k w n = some t) :
    k = ((s.queue.eraseIdx (s.focus.getD 0)) ++ rs).length ∧
    w = rank ((s.queue.eraseIdx (s.focus.getD 0)) ++ rs) := by
  simp [replace, bindOk, guardOk] at h
  obtain ⟨i,hi,_,⟨⟨sz,mass⟩,_⟩,_⟩ := h
  simp [hi,sz,mass]

set_option maxHeartbeats 1200000 in
theorem uniqueEvent
    (a : ∀ r ∈ added e, r = m.annotate r.box)
    (b : ∀ r ∈ added f, r = m.annotate r.box)
    (he : step lim s op e = some t) (hf : step lim s op f = some u) : e = f := by
  unfold step at he
  split at he <;> try contradiction
  all_goals cases f <;> simp only [step] at hf <;> try contradiction
  all_goals try rfl
  all_goals simp [bindOk, guardOk] at he hf

  · rcases he with ⟨e1,rfl,_⟩|⟨e1,rfl,_⟩ <;>
      rcases hf with ⟨f1,rfl,_⟩|⟨f1,rfl,_⟩ <;> first | rfl | simp [e1] at f1
  · rcases he with ⟨_,(⟨e1,rfl,_,x,⟨_,rfl⟩,_⟩ | ⟨e1,rfl,_,x,⟨_,rfl⟩,_⟩)⟩ <;>
      rcases hf with ⟨_,(⟨f1,rfl,_,y,⟨_,rfl⟩,_⟩ | ⟨f1,rfl,_,y,⟨_,rfl⟩,_⟩)⟩ <;>
      first | simp [e1] at f1; done | cases Option.some.inj (x.symm.trans y); rfl
  · obtain ⟨_,x,hx,_⟩ := he
    obtain ⟨_,y,hy,_⟩ := hf
    have eq := Option.some.inj (x.symm.trans y)
    congr 1
    omega
  · rename_i i kids k w j kids' k' w'
    obtain ⟨parent,focus,_,x,hx,lo,hi,axis,_,boxes,left⟩ := he
    obtain ⟨parent',focus',_,y,hy,lo',hi',axis',_,boxes',right⟩ := hf
    cases Option.some.inj (focus.symm.trans focus')
    have eq := Option.some.inj (x.symm.trans y)
    have ji : i = j := by omega
    subst j
    cases Option.some.inj (axis.symm.trans axis')
    have same : kids = kids' := by
      rw [reconstruct (rs:=kids) a,reconstruct (rs:=kids') b,boxes,boxes']
    subst kids'
    rw [(shape left).1, (shape right).1, (shape left).2, (shape right).2]
  · obtain ⟨_,_,_,left⟩ := he
    obtain ⟨_,_,_,right⟩ := hf
    rw [(shape left).1, (shape right).1, (shape left).2, (shape right).2]
  · obtain ⟨_,_,_,left⟩ := he
    obtain ⟨_,_,_,right⟩ := hf
    rw [(shape left).1, (shape right).1, (shape left).2, (shape right).2]
  · obtain ⟨_,_,_,_,left,_⟩ := he
    obtain ⟨_,_,_,_,right,_⟩ := hf
    rw [(shape left).1, (shape right).1, (shape left).2, (shape right).2]

private theorem first {code : List Op} {pc : Nat} {es : Trace}
    (h : run code lim s ((pc,e)::es) = some t) :
    s.stopped = none ∧ s.pc = pc ∧ ∃ op v, code[pc]? = some op ∧
      step lim {s with used := s.used+1} op e = some v ∧ run code lim v es = some t := by
  simp only [run] at h
  split at h
  · next active =>
    simp at active
    split at h
    · contradiction
    · next op lookup =>
      split at h
      · contradiction
      · next v one =>
        split at h
        · exact ⟨active.1.1,active.1.2,op,v,lookup,one,h⟩
        · contradiction
  · contradiction

theorem extend {code : List Op} {partialTrace complete : Trace}
    (a : Exact m partialTrace) (b : Exact m complete)
    (prefixRun : run code lim s partialTrace = some u)
    (done : run code lim s complete = some t) (stop : t.stopped ≠ none) :
    ∃ more, partialTrace ++ more = complete ∧ run code lim u more = some t := by
  induction partialTrace generalizing s complete with
  | nil =>
    simp [run] at prefixRun
    subst s
    exact ⟨complete,rfl,done⟩
  | cons row es ih =>
    rcases row with ⟨pc,e⟩
    obtain ⟨openS,hp,op,v,lookup,one,tail⟩ := first prefixRun
    cases complete with
    | nil =>
      simp [run] at done
      subst s
      exact (stop openS).elim
    | cons row' fs =>
      rcases row' with ⟨pc',f⟩
      obtain ⟨_,hp',op',w,lookup',two,rest⟩ := first done
      cases hp.symm.trans hp'
      cases Option.some.inj (lookup.symm.trans lookup')
      have ea : ∀ r ∈ added e, r = m.annotate r.box :=
        fun r hr => a r (List.mem_append.mpr (.inl hr))
      have eb : ∀ r ∈ added f, r = m.annotate r.box :=
        fun r hr => b r (List.mem_append.mpr (.inl hr))
      cases uniqueEvent ea eb one two
      cases Option.some.inj (one.symm.trans two)
      obtain ⟨more,eq,h⟩ := ih (complete:=fs)
        (fun r hr => a r (List.mem_append.mpr (.inr hr)))
        (fun r hr => b r (List.mem_append.mpr (.inr hr))) tail rest
      exact ⟨more,by simp [eq],h⟩

theorem uniqueExit {code : List Op} {es fs : Trace}
    (a : Exact m es) (b : Exact m fs)
    (left : run code lim s es = some u) (right : run code lim s fs = some t)
    (halt : u.stopped ≠ none) (stop : t.stopped ≠ none) :
    es = fs ∧ u = t := by
  obtain ⟨more,eq,h⟩ := extend a b left right stop
  cases more with
  | nil => exact ⟨by simpa using eq,by simpa [run] using h⟩
  | cons x xs =>
    cases x
    exact (halt (first h).1).elim

def Complete (code : List Op) (reserve : Nat) : Prop :=
  ∀ (model : Model) (box : Box) (limit : Nat), Well box → 5 ≤ limit →
    ∃ es t, run code limit (initial (model.annotate box) 0) es = some t ∧
      Certified model box limit reserve es t ∧
      ∀ fs v, Exact model fs → run code limit (initial (model.annotate box) 0) fs = some v →
        (∃ more, fs ++ more = es ∧ run code limit v more = some t) ∧
        (v.stopped ≠ none → fs = es ∧ v = t)

/-- Total, unique execution for every well-formed integer box. The premise
    on a prefix only checks labels actually introduced by that prefix. -/
theorem complete (p : Plan) (reserve : 9 ≤ p.reserve) : Complete p.code p.reserve := by
  intro m seed lim well room
  obtain ⟨es,t,h,cert⟩ := total p reserve m seed lim well room
  have stop : t.stopped ≠ none := by
    rcases cert.result with ⟨closed,_⟩ | ⟨paused,_⟩
    · simp [closed]
    · simp [paused]
  refine ⟨es,t,h,cert,?_⟩
  intro fs v labels ran
  exact ⟨extend labels cert.labels ran h stop,
         fun halt => uniqueExit labels cert.labels ran h halt stop⟩

theorem certify {code : List Op} {reserve : Nat} {r₀ : Region} {es : Trace}
    (policy : Complete code reserve) (well : Well r₀.box) (room : 5 ≤ lim)
    (consistent : (r₀ :: introduced es).all
      (fun r => decide (m.annotate r.box = r)) = true)
    (ran : run code lim (initial r₀ 0) es = some t) (halt : t.stopped ≠ none) :
    Certified m r₀.box lim reserve es t := by
  have base : m.annotate r₀.box = r₀ := of_decide_eq_true (List.all_eq_true.mp consistent r₀ (by simp))
  have labels : Exact m es := fun r hr =>
    (of_decide_eq_true (List.all_eq_true.mp consistent r (List.mem_cons_of_mem _ hr))).symm
  obtain ⟨fs,u,_,ok,unique⟩ := policy m r₀.box lim well room
  rw [base] at unique
  obtain ⟨rfl,rfl⟩ := (unique es t labels ran).2 halt
  exact ok

private theorem exhausted (p : Plan) {r : Region} (positive : 0 < rank [r])
    (reserve : 9 ≤ p.reserve) (short : lim < 5) :
    ∃ es t, run p.code lim (initial r 0) es = some t ∧
      introduced es = [] ∧ t.stopped = none ∧ t.used = lim := by
  have pos : (0 : Int) < rank [r] := by omega
  let xs := [(0,Event.start),(1,.loop true (rank [r])),(2,.test false),(4,.test true)]
  let state := fun pc u old => (⟨pc,u,[r],none,none,old,none⟩ : State)
  have rpos : (0 : Int) < (p.reserve : Int) := by omega
  have cases' : lim = 0 ∨ lim = 1 ∨ lim = 2 ∨ lim = 3 ∨ lim = 4 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl
  · exact ⟨[],initial r 0,rfl,rfl,rfl,rfl⟩
  · exact ⟨[(0,.start)],state 1 1 none,rfl,rfl,rfl,rfl⟩
  · refine ⟨xs.take 2,state 2 2 (some (rank [r])),?_,rfl,rfl,rfl⟩
    simp [xs,state,run,initial,Plan.code,Plan.compile,step,test,number,guard,pos]
  · refine ⟨xs.take 3,state 4 3 (some (rank [r])),?_,rfl,rfl,rfl⟩
    simp [xs,state,run,initial,Plan.code,Plan.compile,step,test,number,guard,pos,improves]
  · refine ⟨xs,state 5 4 (some (rank [r])),?_,rfl,rfl,rfl⟩
    simp [xs,state,run,initial,Plan.code,Plan.compile,step,test,number,guard,pos,improves,rpos]

theorem minimum (p : Plan) (reserve : 9 ≤ p.reserve) {box : Box} {es : Trace}
    (well : Well box) (labels : Exact m es)
    (ran : run p.code lim (initial (m.annotate box) 0) es = some t)
    (halt : t.stopped ≠ none) : 5 ≤ lim := by
  by_cases enough : 5 ≤ lim
  · exact enough
  have pos : 0 < rank [m.annotate box] := by
    simpa [rank,Model.annotate] using positive well
  obtain ⟨fs,v,h,no,openV,used⟩ := exhausted p pos reserve (by omega : lim < 5)
  have vacuous : Exact m fs := by simp [Exact,no]
  obtain ⟨more,_,done⟩ := extend vacuous labels h ran halt
  cases more with
  | nil =>
    simp [run] at done
    subst v
    contradiction
  | cons row more =>
    cases row
    simp [run,used] at done

def Minimum (code : List Op) : Prop :=
  ∀ (model : Model) (box : Box) (limit : Nat) (es : Trace) (t : State),
    Well box → Exact model es →
    run code limit (initial (model.annotate box) 0) es = some t → t.stopped ≠ none → 5 ≤ limit

theorem needsFive (p : Plan) (reserve : 9 ≤ p.reserve) : Minimum p.code :=
  fun _ _ _ _ _ well labels ran stop => minimum p reserve well labels ran stop

end ORProof.Queue.Policy
