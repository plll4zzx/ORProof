import ORProof.BoxPolicy

namespace ORProof.Queue.Policy
open Enclosure

structure Plan where
  tail : Bool
  last : Bool
  reserve : Nat

def Plan.position (p : Plan) : Num :=
  if p.tail then .sub .count (.lit 1) else .lit 0

def Plan.axis (p : Plan) : Num := if p.last then .last else .first

/-- Constant-fold the contract flag and remaining steps. The proof clock
    still checks every instruction but is invisible in decision mode. -/
def Plan.compile (p : Plan) (limited : Bool) : List Op :=
  let flag : Guard := if limited then .bounded else .lt (.lit 0) (.lit 0)
  [.start 1,
   .loop (.lt (.lit 0) .count) (.either (.lt (.lit 0) .mass) (.eq .count (.lit 0))) .mass 2 14,
   .test (.both flag .closed) 3 4, .finish,
   .test (.both flag (.lt (if limited then .left else .lit 0) (.lit p.reserve))) 5 6, .pause,
   .focus p.position 7, .test .empty 8 9, .exclude 1,
   .test .prunable 10 11, .prune 1,
   .test (.eq .width (.lit 0)) 12 13, .visit 1, .split p.axis 1, .finish]

def Plan.code (p : Plan) := p.compile true

/-- Control outcomes of the loop. cap accounts for the start and at most
    eight instructions per modification. Four further ticks suffice to stop. -/
def Exit (p : Plan) (limited : Bool) (lim cap : Nat) (t : State) : Prop :=
  t.used ≤ cap + 4 ∧ (limited = false → t.queue = []) ∧
  ((t.stopped = some false ∧ test t lim .closed = some true) ∨
   (t.stopped = some true ∧ 0 < rank t.queue ∧ lim + 5 < cap + p.reserve))

private def Can (p : Plan) (limited : Bool) (m : Model) (seed : Box) (lim cap : Nat) (s : State) :=
  ∃ es t, run (p.compile limited) lim s es = some t ∧
    (∀ r ∈ introduced es, Good m seed r) ∧ Exit p limited lim cap t

variable {p : Plan} {limited : Bool} {m : Model} {seed : Box} {lim cap u : Nat}
    {q : List Region} {b : Best} {prev : Option Int} {s t : State}

private def atPC (pc u : Nat) (q : List Region) (b : Best) (prev : Option Int)
    (focus : Option Nat := none) : State :=
  ⟨pc,u,q,focus,b,prev,none⟩

private theorem push {pc : Nat} {focus : Option Nat} (e : Event) (t : State)
    (room : u < lim)
    (ok : step lim {atPC pc u q b prev focus with used := u+1} ((p.compile limited)[pc]?.getD .finish) e = some t)
    (index : pc < 15) (charge : t.used = u+1)
    (labels : ∀ r ∈ added e, Good m seed r)
    (tail : Can p limited m seed lim cap t) :
    Can p limited m seed lim cap (atPC pc u q b prev focus) := by
  obtain ⟨es,last,h,goods,done⟩ := tail
  have valid : pc < (p.compile limited).length := by simpa [Plan.compile] using index
  rw [List.getElem?_eq_getElem valid] at ok
  refine ⟨(pc,e)::es,last,?_,?_,done⟩
  · simp only [run, atPC, beq_self_eq_true, Option.isNone_none, Bool.true_and,decide_eq_true room,
               if_true,List.getElem?_eq_getElem valid]
    change step lim (atPC pc (u+1) q b prev focus) (p.compile limited)[pc] e = some t at ok
    simp only [atPC] at ok
    rw [ok]
    simp [charge,h]
  · change ∀ r ∈ added e ++ introduced es, Good m seed r
    exact fun r hr => (List.mem_append.mp hr).elim (labels r) (goods r)

private theorem endHere (done : Exit p limited lim cap t) : Can p limited m seed lim cap t :=
  ⟨[],t,rfl,by simp [introduced],done⟩

private theorem closeAt {pc : Nat} (code : (p.compile limited)[pc]? = some .finish) (index : pc < 15)
    (clock : u < lim) (bound : u+1 ≤ cap+4)
    (empty : limited = false → q = [])
    (closed : q.all (fun z => !(improves b z.dual)) = true) :
    Can p limited m seed lim cap (atPC pc u q b prev) := by
  apply push .finish ⟨pc,u+1,q,none,b,prev,some false⟩ clock _ index rfl (by simp [added])
  · exact endHere ⟨bound,empty,.inl ⟨rfl,congrArg some closed⟩⟩
  · simp [code,atPC,step,test,closed,guard]

private theorem pauseAt (on : limited = true) (room : u+1 ≤ lim) (cost : u+1 ≤ cap+4)
    (nonempty : q ≠ []) (pos : 0 < rank q) (tight : lim+5 < cap+p.reserve) :
    Can p limited m seed lim cap (atPC 5 u q b prev) := by
  apply push .pause ⟨5,u+1,q,none,b,prev,some true⟩ room _ (by decide) rfl (by simp [added])
  · exact endHere ⟨cost,by simp [on],.inr ⟨rfl,pos,tight⟩⟩
  · simp [Plan.compile,atPC,step,nonempty,guard]

private theorem freeChoice (p : Plan) {r : Region} (cur : s.current = some r)
    (w : Well r.box) (someFree : free r.box ≠ []) (lim : Nat) :
    ∃ (i : Nat) (lo hi : Int), number s lim p.axis = some (i : Int) ∧ r.box[i]? = some (lo,hi) ∧ lo < hi := by
  cases order : p.last with
  | false =>
    obtain ⟨lo,hi,get,lt⟩ := axisValid w (List.head_mem someFree)
    exact ⟨_,lo,hi,by simp [Plan.axis,order,number,cur,List.head?_eq_head someFree],get,lt⟩
  | true =>
    obtain ⟨lo,hi,get,lt⟩ := axisValid w (List.getLast_mem someFree)
    exact ⟨_,lo,hi,by simp [Plan.axis,order,number,cur,List.getLast?_eq_getLast someFree],get,lt⟩

private def oldRank (q : List Region) : Option Int := some (rank q)

private def Again (p : Plan) (limited : Bool) (m : Model) (seed : Box) (lim cap : Nat) (q : List Region) (untilTick : Nat) :=
  ∀ new best time, (∀ z ∈ new, Good m seed z) → rank new < rank q → time ≤ untilTick →
    Can p limited m seed lim cap (atPC 1 time new best (oldRank q))

private theorem advance {i : Nat} {r : Region} (good : ∀ z ∈ q, Good m seed z)
    (get : q[i]? = some r) (room : u+4 ≤ lim)
    (again : Again p limited m seed lim cap q (u+4)) :
    Can p limited m seed lim cap (atPC 7 u q b (oldRank q) (some i)) := by
  have parent := good r (List.mem_of_getElem? get)
  have index := (List.getElem?_eq_some_iff.mp get).choose
  let rest := q.eraseIdx i
  have restGood : ∀ z ∈ rest, Good m seed z :=
    fun z hz => good z (List.mem_of_mem_eraseIdx hz)
  have less : rank rest < rank q := by
    rw [removeRank get]
    exact Nat.lt_add_of_pos_right (positive parent.1)
  by_cases empty : r.empty = true
  · refine push (.test true) (atPC 8 (u+1) q b (oldRank q) (some i)) (by omega)
      ?_ (by decide) rfl (by simp [added]) ?_
    · simp [Plan.compile,atPC,step,test,State.current,get,empty,guard]
    refine push (.exclude rest.length (rank rest)) (atPC 1 (u+2) rest b (oldRank q)) (by omega)
      ?_ (by decide) rfl (by simp [added]) (again rest b _ restGood less (by omega))
    simp [Plan.compile,atPC,step,State.current,get,empty,guard,replace,index,← show rest = q.eraseIdx i from rfl,less]
  refine push (.test false) (atPC 9 (u+1) q b (oldRank q) (some i)) (by omega)
    ?_ (by decide) rfl (by simp [added]) ?_
  · simp [Plan.compile,atPC,step,test,State.current,get,empty,guard]
  by_cases cut : improves b r.dual = false
  · refine push (.test true) (atPC 10 (u+2) q b (oldRank q) (some i)) (by omega)
      ?_ (by decide) rfl (by simp [added]) ?_
    · simp [Plan.compile,atPC,step,test,State.current,get,cut,guard]
    refine push (.prune rest.length (rank rest)) (atPC 1 (u+3) rest b (oldRank q)) (by omega)
      ?_ (by decide) rfl (by simp [added]) (again rest b _ restGood less (by omega))
    simp [Plan.compile,atPC,step,State.current,get,cut,guard,replace,index,← show rest = q.eraseIdx i from rfl,less]
  have win : improves b r.dual = true := by simpa using cut
  refine push (.test false) (atPC 11 (u+2) q b (oldRank q) (some i)) (by omega)
    ?_ (by decide) rfl (by simp [added]) ?_
  · simp [Plan.compile,atPC,step,test,State.current,get,win,guard]
  by_cases fixed : free r.box = []
  · refine push (.test true) (atPC 12 (u+3) q b (oldRank q) (some i)) (by omega)
      ?_ (by decide) rfl (by simp [added]) ?_
    · simp [Plan.compile,atPC,step,test,number,State.current,get,fixed,guard]
    let best : Best := some (r.box.map Prod.fst,r.dual)
    refine push (.visit rest.length (rank rest)) (atPC 1 (u+4) rest best (oldRank q)) (by omega)
      ?_ (by decide) rfl (by simp [added]) (again rest best _ restGood less (by omega))
    simp [Plan.compile,atPC,step,State.current,get,empty,win,fixed,guard,replace,index,
          ← show rest = q.eraseIdx i from rfl,less,best]
  refine push (.test false) (atPC 13 (u+3) q b (oldRank q) (some i)) (by omega)
    ?_ (by decide) rfl (by simp [added]) ?_
  · have n : (↑(free r.box).length : Int) ≠ 0 := by
      have := List.length_pos_iff.mpr fixed
      omega
    simp [Plan.compile,atPC,step,test,number,State.current,get,n,guard]
  let s := atPC 13 (u+4) q b (oldRank q) (some i)
  have cur : s.current = some r := by simp [s,atPC,State.current,get]
  obtain ⟨j,lo,hi,axis,pair,lt⟩ := freeChoice p cur parent.1 fixed lim
  let kids := children m r.box j lo hi
  have nextGood : ∀ z ∈ rest ++ kids, Good m seed z :=
    fun z hz => (List.mem_append.mp hz).elim (restGood z) (childGood parent pair z)
  have down : rank (rest ++ kids) < rank q := by
    rw [appendRank,removeRank get]
    exact Nat.add_lt_add_left (childRank m parent.1 pair lt) _
  refine push (.split j kids (rest ++ kids).length (rank (rest ++ kids)))
    (atPC 1 (u+4) (rest ++ kids) b (oldRank q)) (by omega)
    ?_ (by decide) rfl (childGood parent pair) (again _ b _ nextGood down (by omega))
  have boxes : kids.map Region.box = _ := childBoxes m r.box j lo hi
  change step lim s (.split p.axis 1) _ = _
  simp only [step,cur,Option.bind_some,axis,beq_self_eq_true,guard,if_true,lt,pair,
    boxes,decide_true,Option.pure_def]
  simp [s,atPC,replace,guard,index,← show rest = q.eraseIdx i from rfl,down,pair,lt]

private theorem choose (p : Plan) (q : List Region) (nonempty : q ≠ []) (lim u : Nat) (b : Best) :
    ∃ (i : Nat) (r : Region), q[i]? = some r ∧
      number (atPC 6 u q b (oldRank q)) lim p.position = some (i : Int) := by
  have pos := List.length_pos_iff.mpr nonempty
  cases order : p.tail with
  | false =>
    exact ⟨0,q[0],List.getElem?_eq_getElem pos, by simp [Plan.position,order,number]⟩
  | true =>
    have le : q.length - 1 < q.length := by omega
    exact ⟨q.length-1,q[q.length-1],List.getElem?_eq_getElem le,
      by simp [Plan.position,order,number,atPC]; omega⟩

private theorem body (safe : if limited then 9 ≤ p.reserve else cap + 4 ≤ lim) (good : ∀ z ∈ q, Good m seed z)
    (nonempty : q ≠ []) (room : u+4 ≤ lim) (bound : u+8*rank q ≤ cap)
    (again : u+12 ≤ lim → Again p limited m seed lim cap q (u+8)) :
    Can p limited m seed lim cap (atPC 2 (u+1) q b (oldRank q)) := by
  have pos := rankPositive good nonempty
  by_cases done : limited = true ∧ q.all (fun z => !(improves b z.dual)) = true
  · refine push (.test true) (atPC 3 (u+2) q b (oldRank q)) (by omega)
      ?_ (by decide) rfl (by simp [added]) (closeAt rfl (by decide) (by omega) (by omega) (by simp [done.1]) done.2)
    simp [Plan.compile,atPC,step,test,done.1,done.2,guard]
  refine push (.test false) (atPC 4 (u+2) q b (oldRank q)) (by omega)
    ?_ (by decide) rfl (by simp [added]) ?_
  · cases limited <;> simp [Plan.compile,atPC,step,test,number,guard] at done ⊢
    simp [done]
  by_cases low : limited = true ∧ (↑(lim - (u+3)) : Int) < (p.reserve : Int)
  · refine push (.test true) (atPC 5 (u+3) q b (oldRank q)) (by omega)
      ?_ (by decide) rfl (by simp [added]) (pauseAt low.1 (by omega) (by omega) nonempty pos (by omega))
    simp [Plan.compile,atPC,step,test,number,guard,low.1,low.2]
  have enough : u+12 ≤ lim := by
    cases limited <;> simp at safe low <;> omega
  refine push (.test false) (atPC 6 (u+3) q b (oldRank q)) (by omega)
    ?_ (by decide) rfl (by simp [added]) ?_
  · cases limited <;> simp [Plan.compile,atPC,step,test,number,guard] at low ⊢
    simp [low]
  obtain ⟨i,r,get,num⟩ := choose p q nonempty lim (u+4) b
  refine push (.focus i) (atPC 7 (u+4) q b (oldRank q) (some i)) (by omega)
    ?_ (by decide) rfl (by simp [added]) (advance good get (by omega) (again enough))
  have idx := (List.getElem?_eq_some_iff.mp get).choose
  change step lim (atPC 6 (u+4) q b (oldRank q)) (.focus p.position 7) (.focus i) = _
  simp only [step,num,Option.bind_some]
  simp [atPC,guard,idx]

private theorem loop (safe : if limited then 9 ≤ p.reserve else cap + 4 ≤ lim) (good : ∀ z ∈ q, Good m seed z)
    (room : u+4 ≤ lim) (bound : u+8*rank q ≤ cap)
    (desc : ∀ prior, prev = some prior → (rank q : Int) < prior) :
    Can p limited m seed lim cap (atPC 1 u q b prev) := by
  generalize eq : rank q = n
  induction n using Nat.strongRecOn generalizing q u b prev with
  | ind n ih =>
    by_cases no : q = []
    · subst q
      refine push (.loop false 0) (atPC 14 (u+1) [] b none) (by omega)
        ?_ (by decide) rfl (by simp [added]) (closeAt rfl (by decide) (by omega) (by omega) (fun _ => rfl) rfl)
      cases hp : prev with
      | none => rfl
      | some prior =>
        have down : (0 : Int) < prior := desc prior hp
        simp [Plan.compile,atPC,step,test,number,rank,guard,down]
    have pos := rankPositive good no
    have positive : (0 : Int) < rank q := by omega
    have nonempty : (0 : Int) < q.length := by have := List.length_pos_iff.mpr no; omega
    refine push (.loop true (rank q)) (atPC 2 (u+1) q b (oldRank q)) (by omega)
      ?_ (by decide) rfl (by simp [added]) (body safe good no room bound ?_)
    · cases hp : prev with
      | none => simp [Plan.compile,atPC,step,test,number,guard,oldRank,positive,nonempty]
      | some prior =>
        have down := desc prior hp
        simp [Plan.compile,atPC,step,test,number,guard,oldRank,positive,nonempty,down]
    · intro enough new best time ok less clock
      refine ih (rank new) (by omega) ok (by omega) (by omega) ?_ rfl
      intro prior h
      simp [oldRank] at h
      omega

/-- The postcondition uses the same normalized minimization convention as the
    machine. An open frontier is never interpreted as an infeasibility proof. -/
def Solved (m : Model) (seed : Box) (t : State) : Prop :=
  match t.best with
  | none => Regions.Empty (Root m seed)
  | some (xs,v) => Root m seed xs ∧ m.value xs = v ∧ Regions.Bound m.value (Root m seed) v

def Answer (m : Model) (seed : Box) (t : State) : Prop :=
  (t.stopped = some false ∧ Solved m seed t) ∨
  (t.stopped = some true ∧ 0 < rank t.queue ∧
    ∃ l, lower t.queue t.best = some l ∧ Regions.Bound m.value (Root m seed) l)

private theorem hasPrice (pos : 0 < rank q) (b : Best) : ∃ l, lower q b = some l := by
  let f := fun (a : Option Int) (r : Region) => some (min (a.getD r.dual) r.dual)
  have somePrice (rs : List Region) (v : Int) : ∃ w, rs.foldl f (some v) = some w := by
    induction rs generalizing v with
    | nil => exact ⟨_,rfl⟩
    | cons r t ih => exact ih _
  cases q with
  | nil => simp [rank] at pos
  | cons r rs => exact somePrice rs _

private theorem answer (inv : Invariant m.value (Root m seed) id t.queue t.best)
    (stop : Exit p limited lim cap t) : Answer m seed t := by
  rcases stop.2.2 with ⟨halt,closed⟩ | ⟨pause,pos,_⟩
  · refine .inl ⟨halt,?_⟩
    have h := inv.closed closed
    unfold Solved
    cases eq : t.best with
    | none => rw [eq] at h; exact h
    | some pair =>
      obtain ⟨xs,v⟩ := pair
      rw [eq] at h
      obtain ⟨x,hx,hp,cost,bound⟩ := h
      change x = xs at hp
      subst xs
      exact ⟨hx,cost,bound⟩
  · obtain ⟨l,price⟩ := hasPrice pos t.best
    exact .inr ⟨pause,pos,l,price,inv.bound price⟩

def Exact (m : Model) (es : Trace) :=
  ∀ r ∈ introduced es, r = m.annotate r.box

structure Certified (m : Model) (seed : Box) (lim reserve : Nat) (es : Trace) (t : State) : Prop where
  labels : Exact m es
  clock : t.used = es.length
  budget : t.used ≤ lim
  steps : t.used ≤ 8 * weight seed + 5
  progress : rank t.queue + transitions es ≤ weight seed
  invariant : Invariant m.value (Root m seed) id t.queue t.best
  result : Answer m seed t
  sufficient : 8 * weight seed + reserve ≤ lim + 4 → t.stopped = some false

def Total (program : List Op) (reserve : Nat) : Prop :=
  ∀ (model : Model) (box : Box) (limit : Nat), Well box → 5 ≤ limit →
    ∃ es t, run program limit (initial (model.annotate box) 0) es = some t ∧
      Certified model box limit reserve es t

private theorem totalFor (p : Plan) (limited : Bool) (m : Model) (seed : Box) (lim : Nat)
    (well : Well seed) (room : 5 ≤ lim)
    (safe : if limited then 9 ≤ p.reserve else 1 + 8 * weight seed + 4 ≤ lim) :
    ∃ es t, run (p.compile limited) lim (initial (m.annotate seed) 0) es = some t ∧
      Certified m seed lim p.reserve es t ∧
      (limited = false → t.stopped = some false ∧ t.queue = []) := by
  let root := m.annotate seed
  have init : Good m seed root := ⟨well,fun _ h => h,rfl⟩
  have good : ∀ z ∈ [root], Good m seed z := by simpa using init
  have cost : rank [root] = weight seed := by simp [rank,root,Model.annotate]
  have ok : Can p limited m seed lim (1+8*weight seed) (initial root 0) := by
    change Can p limited m seed lim _ (atPC 0 0 [root] none none)
    refine push .start (atPC 1 1 [root] none none) (by omega) rfl (by decide) rfl
      (by simp [added]) ?_
    exact loop safe good room (by simp [cost]) (by simp)
  obtain ⟨es,t,h,labels,done⟩ := ok
  have ann : ∀ z ∈ root :: introduced es, Annotated m.value (Root m seed) id z := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | mem
    · exact annotated init
    · exact annotated (labels z mem)
  obtain ⟨inv,less⟩ := fromRoot (fun x hx => hx.1) ann h
  obtain ⟨used,clockOk⟩ := clock (by exact Nat.zero_le _) h
  refine ⟨es,t,h,⟨fun z hz => (labels z hz).2.2,by simpa [initial] using used, clockOk,
          ?_,cost ▸ less,inv,answer inv done,?_⟩,?_⟩
  · have := done.1
    omega
  · intro enough
    rcases done.2.2 with ⟨closed,_⟩ | ⟨_,_,short⟩
    · exact closed
    · omega

  · intro off
    have empty := done.2.1 off
    rcases done.2.2 with ⟨closed,_⟩ | ⟨_,pos,_⟩
    · exact ⟨closed,empty⟩
    · simp [empty,rank] at pos

theorem total (p : Plan) (reserve : 9 ≤ p.reserve) : Total p.code p.reserve := by
  intro m seed lim well room
  obtain ⟨es,t,h,c,_⟩ := totalFor p true m seed lim well room reserve
  exact ⟨es,t,h,c⟩

/-- Decision contracts do not consult remaining fuel or stop at a closed nonempty queue. -/
theorem drain (p : Plan) (m : Model) (seed : Box) (well : Well seed)
    (lim : Nat) (enough : 8 * weight seed + 5 ≤ lim) :
    ∃ es t, run (p.compile false) lim (initial (m.annotate seed) 0) es = some t ∧
      Certified m seed lim p.reserve es t ∧ t.stopped = some false ∧ t.queue = [] := by
  obtain ⟨es,t,h,c,off⟩ := totalFor p false m seed lim well (by omega) (by simp; omega)
  exact ⟨es,t,h,c,off rfl⟩

end ORProof.Queue.Policy
