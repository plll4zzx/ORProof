import ORProof.Information

/- Finite multistage recourse on the same integer domain as a fixed task. -/
namespace ORProof.Recourse
open Lean ORProof.Semantics

structure Slot where
  name : String
  stage : Nat
  deriving FromJson, ToExpr

structure Schedule where
  schema : String
  information_sha256 : String
  variables : List Slot
  max_reads : Nat
  deriving FromJson, ToExpr

structure Probe where
  signal : Nat
  equals : String
  deriving FromJson, ToExpr, DecidableEq

structure Branch where
  guards : List Nat
  value : Int
  deriving FromJson, ToExpr, DecidableEq

structure Selector where
  name : String
  branches : List Branch
  fallback : Int
  deriving FromJson, ToExpr, DecidableEq

structure Program where
  schema : String
  probes : List Probe
  selectors : List Selector
  deriving FromJson, ToExpr, DecidableEq

structure Event where
  value : Int
  reads : List Nat
  deriving FromJson, ToExpr, DecidableEq

elab "readSchedule " raw:str : term => do
  match Json.parse raw.getString >>= (fromJson? (α := Schedule)) with
  | .ok x => return toExpr x
  | .error e => throwError e

elab "readSelectors " raw:str : term => do
  match Json.parse raw.getString >>= (fromJson? (α := Program)) with
  | .ok x => return toExpr x
  | .error e => throwError e

elab "readEvents " raw:str : term => do
  match Json.parse raw.getString >>= (fromJson? (α := List (List Event))) with
  | .ok x => return toExpr x
  | .error e => throwError e

def aligned (t : Task) (d : Schedule) (key : String) (horizon : Nat) : Bool :=
  d.schema == "orproof.commitments.v1" && d.information_sha256 == key &&
  d.variables.map Slot.name == t.variables.map Variable.name &&
  d.variables.all fun s => decide (s.stage ≤ horizon)

abbrev History := List String

/-- Every coordinate is a function of its own prefix, even off the scenario list. -/
def agrees : List Slot → History → History → Point → Point → Bool
  | [], _, _, [], [] => true
  | d :: ds, x, y, a :: ps, b :: qs =>
    (x.take d.stage != y.take d.stage || a == b) && agrees ds x y ps qs
  | _, _, _, _, _ => false

def Causal (ds : List Slot) (π : History → Point) : Prop :=
  ∀ x y, agrees ds x y (π x) (π y) = true

def Realizable (vs : List Variable) (cs : Cases) (ds : List Slot) : Prop :=
  ∃ π, Causal ds π ∧ ∀ c ∈ cs,
    inside vs (π c.2.history) ∧ accepts c.1 (π c.2.history) = true

/-- Resolve indirect reads before execution, including branches masked by prior tests. -/
def refs (ps : List Probe) (b : Branch) : List Nat :=
  b.guards.map fun i => (ps[i]?.getD ⟨0,""⟩).signal

def footprint (ps : List Probe) (bs : List Branch) := bs.flatMap (refs ps)

def permitted (k : Nat) (is : List Nat) :=
  is.all fun i => decide (0 < i ∧ i ≤ k)

def cost (p : Program) := (p.selectors.map fun s => (footprint p.probes s.branches).length).sum

def checked (d : Schedule) (p : Program) : Bool :=
  p.schema == "orproof.selector.v1" && decide (cost p ≤ d.max_reads) &&
  p.selectors.map Selector.name == d.variables.map Slot.name &&
  (d.variables.zip p.selectors).all fun (slot,s) =>
    permitted slot.stage (footprint p.probes s.branches)

/-- Only the supplied prefix is addressable. A branch charges its entire guard
    vector. Later branches are skipped after a match. -/
def choose (ps : List Probe) (visible : History) (fallback : Int) : List Branch → Event
  | [] => ⟨fallback,[]⟩
  | b :: bs =>
    let tests := b.guards.map fun i =>
      let q := ps[i]?.getD ⟨0,""⟩
      visible[q.signal-1]? == some q.equals
    if tests.all id then ⟨b.value, refs ps b⟩ else
      let e := choose ps visible fallback bs
      ⟨e.value, refs ps b ++ e.reads⟩

def emit (ps : List Probe) (slot : Slot) (s : Selector) (x : History) :=
  choose ps (x.take slot.stage) s.fallback s.branches

theorem samePrefix (ps : List Probe) (slot : Slot) (s : Selector) (x y : History)
    (h : x.take slot.stage = y.take slot.stage) :
    emit ps slot s x = emit ps slot s y := by simp [emit,h]

theorem charged (ps : List Probe) (v : History) (fallback : Int) (bs : List Branch) :
    ∃ tail, (choose ps v fallback bs).reads ++ tail = footprint ps bs := by
  induction bs with
  | nil => exact ⟨[],rfl⟩
  | cons b bs ih =>
    obtain ⟨tail, ht⟩ := ih
    simp only [choose]
    split
    · exact ⟨footprint ps bs, rfl⟩
    · exact ⟨tail, by simp only [List.append_assoc, ht, footprint, List.flatMap_cons]⟩

theorem readSafety (ps : List Probe) (slot : Slot) (s : Selector) (x : History)
    (h : permitted slot.stage (footprint ps s.branches) = true) :
    (∀ i ∈ (emit ps slot s x).reads, 0 < i ∧ i ≤ slot.stage) ∧
    (emit ps slot s x).reads.length ≤ (footprint ps s.branches).length := by
  obtain ⟨tail, e⟩ := charged ps (x.take slot.stage) s.fallback s.branches
  unfold emit
  rw [← e] at h ⊢
  simp [permitted] at h
  exact ⟨h.1, by simp⟩

def run (ps : List Probe) (ds : List Slot) (ss : List Selector) (x : History) :=
  (ds.zip ss).map fun z => emit ps z.1 z.2 x

def output (ps : List Probe) (ds : List Slot) (ss : List Selector) (x : History) :=
  (run ps ds ss x).map Event.value

theorem nonanticipative (ps : List Probe) (ds : List Slot) (ss : List Selector)
    (len : ds.length = ss.length) : Causal ds (output ps ds ss) := by
  intro x y
  induction ds generalizing ss with
  | nil => simp [output,run,agrees]
  | cons d ds ih =>
    cases ss with
    | nil => simp at len
    | cons s ss =>
      have rest := ih ss (by simpa using len)
      simp only [output, run, List.zip_cons_cons, List.map_cons, agrees] at rest ⊢
      rw [rest]
      by_cases h : x.take d.stage = y.take d.stage
      · simp [samePrefix ps d s x y h]
      · simp [h]

def totalReads (events : List Event) := (events.map fun e => e.reads.length).sum

theorem metered (ps : List Probe) (ds : List Slot) (ss : List Selector) (x : History) :
    totalReads (run ps ds ss x) ≤ (ss.map fun s => (footprint ps s.branches).length).sum := by
  induction ds generalizing ss with
  | nil => simp [totalReads,run]
  | cons slot ds ih =>
    cases ss with
    | nil => simp [totalReads,run]
    | cons s ss =>
      obtain ⟨tail,h⟩ := charged ps (x.take slot.stage) s.fallback s.branches
      have le : (emit ps slot s x).reads.length ≤ (footprint ps s.branches).length := by
        unfold emit
        rw [← h]
        simp
      exact Nat.add_le_add le (ih ss)

theorem withinBudget (d : Schedule) (p : Program) (h : checked d p = true) (x : History) :
    totalReads (run p.probes d.variables p.selectors x) ≤ d.max_reads := by
  simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Nat.le_trans (metered _ _ _ _) h.1.1.2

def Allowed (d : Schedule) (p : Program) : Prop :=
  ∀ pair ∈ d.variables.zip p.selectors, ∀ x : History,
    ∀ i ∈ (emit p.probes pair.1 pair.2 x).reads, 0 < i ∧ i ≤ pair.1.stage

theorem authorized (d : Schedule) (p : Program) (h : checked d p = true) : Allowed d p := by
  simp only [checked, Bool.and_eq_true] at h
  intro pair mem x
  exact (readSafety _ _ _ x (List.all_eq_true.mp h.2 pair mem)).1

def execute (d : Schedule) (p : Program) (cs : Cases) :=
  cs.map fun c => run p.probes d.variables p.selectors c.2.history

theorem realizes (vs : List Variable) (cs : Cases) (d : Schedule) (p : Program)
    (len : d.variables.length = p.selectors.length)
    (ok : (cs.all fun c =>
      let a := output p.probes d.variables p.selectors c.2.history
      decide (a ∈ box vs) && accepts c.1 a) = true) :
    Realizable vs cs d.variables := by
  refine ⟨_, nonanticipative p.probes _ _ len, ?_⟩
  simpa only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, coverage] using ok

/-- Propagation only removes points that have no compatible continuation
    in at least one scenario. This can certify impossibility without enumerating policies. -/
abbrev Pool := List (History × List Point)

def initial (vs : List Variable) (cs : Cases) : Pool :=
  cs.map fun c => (c.2.history, (box vs).filter (accepts c.1))

def keep (ds : List Slot) (pool : Pool) : Pool :=
  pool.map fun r => (r.1, r.2.filter fun p =>
    pool.all fun s => s.2.any fun q => agrees ds r.1 s.1 p q)

def reduce (ds : List Slot) (pool : Pool) : Nat → Pool
  | 0 => pool
  | k+1 => keep ds (reduce ds pool k)

def Retained (π : History → Point) (pool : Pool) : Prop :=
  ∀ r ∈ pool, π r.1 ∈ r.2

theorem preserved (ds : List Slot) (pool : Pool) (π : History → Point)
    (safe : Causal ds π) (h : Retained π pool) (k : Nat) :
    Retained π (reduce ds pool k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact List.mem_filter.mpr ⟨ih s hs, List.all_eq_true.mpr fun t ht =>
      List.any_eq_true.mpr ⟨π t.1, ih t ht, safe _ _⟩⟩

theorem impossible (vs : List Variable) (cs : Cases) (ds : List Slot) (k : Nat)
    (bad : (reduce ds (initial vs cs) k).any (fun r => r.2.isEmpty) = true) :
    ¬ Realizable vs cs ds := by
  rintro ⟨π,hπ,h⟩
  have init : Retained π (initial vs cs) := by
    intro r hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    exact List.mem_filter.mpr ⟨(coverage _ _).mpr (h c hc).1,(h c hc).2⟩
  obtain ⟨r,hr,e⟩ := List.any_eq_true.mp bad
  have mem := preserved _ _ _ hπ init k r hr
  simp at e
  simp [e] at mem

end ORProof.Recourse
