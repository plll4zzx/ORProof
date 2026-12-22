import ORProof.PolicyTotal
import ORProof.QueueExec
import ORProof.TableCorrect

/- A common domain for integer box search and indexed binary decisions.
   The ordered search minimizes negated profit. The table maximizes profit. -/
namespace ORProof.Selection
open Indexed Knapsack Enclosure Queue.Policy

def box (n : Nat) : Queue.Box := List.replicate n (0,1)

def encode (n : Nat) (x : Vec) : List Int := List.ofFn fun i : Fin n => (x i : Int)
def decode (xs : List Int) : Vec := fun i => (xs[i]?.getD 0).toNat

def column (a : Values) (i : Nat) : Term := .mul (.const (a i)) (.coord i)

def linear (a : Values) : Nat → Term
  | 0 => .const 0
  | 1 => column a 0
  | n+2 => .add (linear a (n+1)) (column a (n+1))

def model (n W : Nat) (w : Vec) (v : Values) : Model :=
  ⟨linear v n, .le (linear (fun j => w j) n) (.const W), true⟩

theorem inside {n : Nat} {xs : List Int} :
    Queue.contains (box n) xs = true ↔ xs.length = n ∧
      ∀ i : Nat, i < n → 0 ≤ xs[i]?.getD 0 ∧ xs[i]?.getD 0 ≤ 1 := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [Queue.contains,box]
  | succ n ih =>
    cases xs with
    | nil => simp [Queue.contains,box]
    | cons x xs =>
      have split : Queue.contains (box (n+1)) (x::xs) = true ↔
          (0 ≤ x ∧ x ≤ 1) ∧ Queue.contains (box n) xs = true := by
        simp [Queue.contains,box,List.replicate_succ]
        simp [and_assoc,and_left_comm,and_comm]
      rw [split, ih]
      constructor
      · rintro ⟨hx,len,h⟩
        refine ⟨by simp [len],?_⟩
        rintro (_|i) hi
        · simpa using hx
        · simpa using h i (by omega)
      · rintro ⟨len,h⟩
        exact ⟨by simpa using h 0 (by omega),by simpa using len,
          fun i hi => by simpa using h (i+1) (by omega)⟩

theorem dot (a : Values) (n : Nat) (xs : List Int) (x : Vec)
    (same : ∀ i, i < n → xs[i]?.getD 0 = (x i : Int)) :
    eval xs (linear a n) = value a n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := same n (by omega)
    have prev := ih (fun i hi => same i (by omega))
    cases n with
    | zero => simp [linear,column,eval,value,sumI,e]
    | succ j =>
      change eval xs (linear a (j+1)) + a (j+1) * (xs[j+1]?.getD 0) =
        value a (j+1) x + a (j+1) * (x (j+1) : Int)
      rw [prev,e]

theorem mass (w x : Vec) (n : Nat) :
    value (fun i => w i) n x = (Knapsack.weight w n x : Int) := by
  unfold value Knapsack.weight
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumI,sumN,ih,Int.natCast_add,Int.natCast_mul]

variable {n W : Nat} {w : Vec} {v : Values} {x : Vec} {xs : List Int}

theorem agrees (same : ∀ i, i < n → xs[i]?.getD 0 = (x i : Int)) :
    (accepts xs (model n W w v).constraints = true ↔ Knapsack.weight w n x ≤ W) ∧
    (model n W w v).value xs = -value v n x := by
  simp only [model,accepts,eval,decide_eq_true_eq,Model.value,if_true,
    dot _ n xs x same,mass,Int.ofNat_le,and_self]

theorem forward (v : Values) (h : feasible w n W x) :
    Root (model n W w v) (box n) (encode n x) ∧
    (model n W w v).value (encode n x) = -value v n x := by
  have same : ∀ i, i < n → (encode n x)[i]?.getD 0 = (x i : Int) := by
    intro i hi
    simp [encode,List.getElem?_eq_getElem,hi]
  have eq := agrees (w := w) (W := W) (v := v) same
  refine ⟨⟨inside.mpr ⟨by simp [encode],?_⟩,eq.1.mpr h.2⟩,eq.2⟩
  intro i hi
  rw [same i hi]
  have := h.1 i hi
  omega

theorem backward (h : Root (model n W w v) (box n) xs) :
    feasible w n W (decode xs) ∧ (model n W w v).value xs = -value v n (decode xs) ∧
    encode n (decode xs) = xs := by
  obtain ⟨len,bits⟩ := inside.mp h.1
  have same : ∀ i, i < n → xs[i]?.getD 0 = (decode xs i : Int) := by
    intro i hi
    exact (Int.toNat_of_nonneg (bits i hi).1).symm
  have eq := agrees (w := w) (W := W) (v := v) same
  refine ⟨⟨?_,eq.1.mp h.2⟩,eq.2,?_⟩
  · intro i hi
    have := bits i hi
    unfold decode
    omega
  · apply List.ext_getElem (by simp [encode,len])
    intro i _ hi
    have e := same i (by omega)
    simpa [encode,List.getElem?_eq_getElem hi] using e.symm

/-- Exact closure in the queue machine for any well-formed integer box.
    The limit is a proof clock. It is not an early-exit contract. -/
def Drains (code : List Queue.Op) : Prop :=
  ∀ (m : Model) (seed : Queue.Box) (lim : Nat), Well seed → 8 * Queue.weight seed + 5 ≤ lim →
    ∃ es t, Queue.run code lim (Queue.initial (m.annotate seed) 0) es = some t ∧
      Exact m es ∧ t.used = es.length ∧ t.used ≤ 8 * Queue.weight seed + 5 ∧
      Queue.transitions es ≤ Queue.weight seed ∧ t.stopped = some false ∧ t.queue = [] ∧
      Solved m seed t ∧
      ∀ fs s, Exact m fs → Queue.run code lim (Queue.initial (m.annotate seed) 0) fs = some s →
        (∃ tail, fs ++ tail = es ∧ Queue.run code lim s tail = some t) ∧
        (s.stopped ≠ none → fs = es ∧ s = t)

theorem exhaust (p : Plan) : Drains (p.compile false) := by
  intro m seed lim well enough
  obtain ⟨es,t,h,cert,stop,empty⟩ := drain p m seed well lim enough
  have halt : t.stopped ≠ none := by simp [stop]
  have solved : Solved m seed t := by
    rcases cert.result with ⟨_,ok⟩ | ⟨pause,_⟩
    · exact ok
    · simp [stop] at pause
  refine ⟨es,t,h,cert.labels,cert.clock,cert.steps,?_,stop,empty,solved,?_⟩
  · have := cert.progress
    omega
  · intro fs s labels run
    exact ⟨extend labels cert.labels run h halt,fun last => uniqueExit labels cert.labels run h last halt⟩

theorem cube (n : Nat) : Queue.weight (box n) = 3^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [box,List.replicate_succ,weight_cons]
    change 3 * Queue.weight (box n) = _
    rw [ih,Nat.pow_succ,Nat.mul_comm]

def Optimal (w : Vec) (v : Values) (n W : Nat) (x : Vec) :=
  feasible w n W x ∧ ∀ y, feasible w n W y → value v n y ≤ value v n x

theorem recover (t : Queue.State) (h : Solved (model n W w v) (box n) t) :
    ∃ z, t.best = some (encode n z, -value v n z) ∧ Optimal w v n W z := by
  unfold Solved at h
  cases e : t.best with
  | none =>
    rw [e] at h
    have zero : feasible w n W (fun _ => 0) := by
      refine ⟨fun _ _ => by simp,?_⟩
      suffices Knapsack.weight w n (fun _ => 0) = 0 by omega
      clear h
      simp [Knapsack.weight]
      induction n with
      | zero => rfl
      | succ n ih => simp [sumN,ih]
    exact (h _ (forward v zero).1).elim
  | some pair =>
    obtain ⟨ys,k⟩ := pair
    rw [e] at h
    obtain ⟨hy,price,bound⟩ := h
    obtain ⟨legal,cost,bits⟩ := backward hy
    refine ⟨decode ys, by rw [bits,← cost,price],legal,?_⟩
    intro y valid
    obtain ⟨root,eq⟩ := forward v valid
    have lower := bound _ root
    omega

/-- Each witness is checked against every feasible rival. Ties may be broken differently. -/
def Equivalent (code : List Queue.Op)
    (table : Nat → Nat → Vec → Values → Structured.Code TableProgram.Frame) : Prop :=
  ∀ (n W : Nat) (w : Vec) (v : Values),
    ∃ es t z f,
      Queue.run code (8 * 3^n + 5) (Queue.initial ((model n W w v).annotate (box n)) 0) es = some t ∧
      Exact (model n W w v) es ∧ t.used = es.length ∧ t.used ≤ 8 * 3^n + 5 ∧
      Queue.transitions es ≤ 3^n ∧ t.stopped = some false ∧ t.queue = [] ∧
      t.best = some (encode n z, -value v n z) ∧ Optimal w v n W z ∧
      table n W w v {} = some f ∧ f.answer = f.chosen ∧ f.used = Knapsack.weight w n f.answer ∧
      value v n f.answer = f.table (n*(W+1)+W) ∧ Optimal w v n W f.answer ∧
      value v n z = value v n f.answer

theorem compare {code table} (search : Drains code) (dynamic : TableProgram.Solves table) :
    Equivalent code table := by
  intro n W w v
  have well : Well (box n) := by
    intro p hp
    have eq : p = (0,1) := (List.mem_replicate.mp hp).2
    rw [eq]
    decide
  obtain ⟨es,t,run,labels,clock,time,steps,stop,empty,solved,_⟩ :=
    search (model n W w v) (box n) (8 * 3^n + 5) well (by simp [cube])
  rw [cube] at time steps
  obtain ⟨z,best,hz⟩ := recover t solved
  obtain ⟨f,exec,out,used,feas,cell,upper,_⟩ := dynamic n W w v
  exact ⟨es,t,z,f,run,labels,clock,time,steps,stop,empty,best,hz,exec,out,used,cell,
    ⟨feas,upper⟩,Int.le_antisymm (upper z hz.1) (hz.2 f.answer feas)⟩


/-- Transfer the family result to actual, independently checked executions. -/
theorem observed {code table} (eq : Equivalent code table)
    {es : Queue.Trace} {t : Queue.State} {f : TableProgram.Frame}
    (labels : Exact (model n W w v) es)
    (ran : Queue.run code (8 * 3^n + 5) (Queue.initial ((model n W w v).annotate (box n)) 0) es = some t)
    (stop : t.stopped ≠ none) (exec : table n W w v {} = some f) :
    ∃ z, t.queue = [] ∧ t.best = some (encode n z, -value v n z) ∧ Optimal w v n W z ∧
      Optimal w v n W f.answer ∧ value v n z = value v n f.answer ∧
      value v n f.answer = f.table (n*(W+1)+W) := by
  obtain ⟨fs,s,z,g,run,exactLabels,_,_,_,closed,empty,best,hz,out,_,_,cell,hg,same⟩ := eq n W w v
  obtain ⟨_,rfl⟩ := uniqueExit labels exactLabels ran run stop (by simp [closed])
  have := Option.some.inj (exec.symm.trans out)
  subst g
  exact ⟨z,empty,best,hz,hg,same,cell⟩

/-- Discharge an observed search using only its own completeness and trace.
    No competing algorithm is needed to identify the terminating state. -/
theorem observedSearch {code} (search : Drains code) {es : Queue.Trace} {t : Queue.State}
    (labels : Exact (model n W w v) es)
    (ran : Queue.run code (8 * 3^n + 5) (Queue.initial ((model n W w v).annotate (box n)) 0) es = some t)
    (stop : t.stopped ≠ none) :
    ∃ z, t.best = some (encode n z, -value v n z) ∧ Optimal w v n W z := by
  have well : Well (box n) := by
    intro p hp
    rw [(List.mem_replicate.mp hp).2]
    decide
  obtain ⟨_,s,_,_,_,_,_,_,_,solved,complete⟩ :=
    search (model n W w v) (box n) (8 * 3^n + 5) well (by simp [cube])
  have eq := ((complete es t labels ran).2 stop).2
  exact eq.symm ▸ recover s solved

theorem encodeAnswer (n : Nat) (x : Vec) :
    ((List.range n).map x).map Int.ofNat = encode n x := by
  apply List.ext_getElem (by simp [encode])
  intro i hi hj
  simp [encode]

/-- A finite answer identifies only a prefix. Do not require equality of
    arbitrary values beyond the last coordinate. -/
theorem restore (h : Optimal w v n W x) (out : encode n x = xs) :
    Optimal w v n W (decode xs) := by
  subst xs
  have coordEq (i : Nat) (hi : i < n) : decode (encode n x) i = x i := by
    simp [decode,encode,List.getElem?_eq_getElem,hi]
  have totals (j : Nat) (hj : j ≤ n) :
      Knapsack.weight w j (decode (encode n x)) = Knapsack.weight w j x ∧
      value v j (decode (encode n x)) = value v j x := by
    induction j with
    | zero => exact ⟨rfl, rfl⟩
    | succ j ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      unfold Knapsack.weight value at *
      simp only [sumN, sumI, a, b, coordEq j (by omega), and_self]
  obtain ⟨mass,profit⟩ := totals n (Nat.le_refl n)
  exact ⟨⟨fun i hi => (coordEq i hi).symm ▸ h.1.1 i hi, by rw [mass]; exact h.1.2⟩,
    fun y hy => by rw [profit]; exact h.2 y hy⟩

/-- The submitted program itself computes a complete trace and a solved
    state for every well-formed integer box and interval model. -/
def Executes (text : String) : Prop :=
  ∀ (m : Model) (seed : Queue.Box), Well seed →
    ∃ (es : Queue.Trace) (t : Queue.State), t.used = es.length ∧ t.used ≤ 8 * Queue.weight seed + 5 ∧
      Queue.transitions es ≤ Queue.weight seed ∧ t.stopped = some false ∧ t.queue = [] ∧
      Solved m seed t ∧
      ∀ clock, Queue.Exec.fromText text m seed clock =
        if es.length ≤ clock then some (es,t) else none

theorem executable {text : String} {code : List Queue.Op}
    (src : QueueSource.interpret text = some code) (drains : Drains code) :
    Executes text := by
  intro m seed well
  obtain ⟨es,t,ran,labels,used,time,steps,stop,empty,solved,_⟩ :=
    drains m seed (8 * Queue.weight seed + 5) well (Nat.le_refl _)
  have done : Queue.Exec.fromText text m seed (8 * Queue.weight seed + 5) = some (es,t) := by
    simp [Queue.Exec.fromText,src]
    exact Queue.Exec.execute_iff.mpr ⟨labels,ran,stop⟩
  exact ⟨es,t,used,time,steps,stop,empty,solved,Queue.Exec.clockResult done⟩

end ORProof.Selection
