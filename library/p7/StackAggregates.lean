import ORProof.StackMachine
import ORProof.Indexed

namespace ORProof.Segment
open StackMachine Indexed

/-- Evaluate a possibly bound operand while retaining the originating site. -/
def Computes (action : Eval Int) (x : Int) : Prop :=
  ∀ a, ∃ b, action a = some (x,b) ∧ Keeps a b

variable {p : Program} {f : Frame} {t size : Term} {n : Nat} {v : Vec}

theorem readEach {slot i : Nat} (hi : i < n)
    (data : p.inputs[slot]? = some (List.ofFn (fun j : Fin n => (v j.val : Int)))) :
    Computes (evalTerm p f none [↑i] (.index (.input slot) (.localVar 0))) (↑(v i)) := by
  have pos : Yields p f (.num (↑i)) (↑i) := literal _
  have read := observed (j := i) pos data (x := ↑(v i)) (by simp [hi])
  exact read

/-- One induction handles both folds. The seed need not be a neutral element. -/
theorem accumulate (action : Nat → Eval Int) (combine : Int → Int → Int)
    (values spec : Nat → Int) (n : Nat)
    (reads : ∀ i, i < n → Computes (action i) (values i))
    (step : ∀ i, i < n → combine (spec i) (values i) = spec (i+1)) :
    Computes ((List.range n).foldlM (fun b i => do return combine b (← action i)) (spec 0))
      (spec n) := by
  induction n with
  | zero => intro a; exact ⟨a,rfl,rfl,rfl⟩
  | succ n ih =>
    intro a
    obtain ⟨b,h,k⟩ := ih (fun i hi => reads i (by omega)) (fun i hi => step i (by omega)) a
    obtain ⟨c,e,l⟩ := reads n (by omega) b
    refine ⟨c,?_,k.trans l⟩
    simp only [bind,StateT.bind,pure,StateT.pure] at h
    simp [List.range_succ,List.foldlM_append,bind,StateT.bind,h,e,pure,StateT.pure,step n (by omega)]

theorem ceiling {a b : Term} {x y : Nat}
    (num : Yields p f a (↑x)) (den : Yields p f b (↑y)) (pos : 0 < y) :
    Yields p f (.ceilDiv a b) (↑((x+y-1)/y : Nat)) := by
  intro w
  obtain ⟨u,h,k⟩ := num w
  obtain ⟨z,e,l⟩ := den u
  unfold value at h e
  refine ⟨z,?_,k.trans l⟩
  simp [value,evalTerm,bind,StateT.bind,h,e,guard,pos,pure,StateT.pure,
    Int.ofNat_ediv,Int.ofNat_sub (show 1 ≤ x+y by omega)]

def Items (p : Program) (f : Frame) (t : Term) (n : Nat) (v : Vec) :=
  ∀ i, i < n → Computes (evalTerm p f none [↑i] t) (↑(v i))

theorem total (length : Yields p f size (↑n)) (body : Items p f t n v) :
    Yields p f (.sum size t) (↑(sumN n v)) := by
  intro a
  obtain ⟨b,h,k⟩ := length a
  unfold value at h
  obtain ⟨c,e,l⟩ := accumulate (fun i => evalTerm p f none [↑i] t) (· + ·)
    (fun i => ↑(v i)) (fun i => ↑(sumN i v)) n body (by intros; simp [sumN]) b
  refine ⟨c,?_,k.trans l⟩
  simp only [value,evalTerm,bind,StateT.bind,h,Option.bind,guard,Int.ofNat_nonneg,
    ↓reduceIte,pure,StateT.pure]
  exact e

/-- Nonnegative values and a zero default agree with Indexed.peak.
    For a signed maximum the first element must be used as the seed. -/
theorem peakZero (length : Yields p f size (↑n)) (body : Items p f t n v) :
    Yields p f (.maximum size t (.num 0)) (↑(peak n v)) := by
  intro a
  obtain ⟨b,h,k⟩ := length a
  unfold value at h
  cases n with
  | zero =>
    refine ⟨b,?_,k⟩
    simp [value,evalTerm,bind,StateT.bind,h,guard,pure,StateT.pure,peak]
  | succ n =>
    let start := {b with counts := {b.counts with comparisons := b.counts.comparisons + n}}
    obtain ⟨c,first,fc⟩ := body 0 (by omega) start
    obtain ⟨d,e,l⟩ := accumulate (fun i => evalTerm p f none [↑i+1] t) max
      (fun i => ↑(v (i+1))) (fun i => ↑(peak (i+1) v)) n
      (fun i hi => by simpa using body (i+1) (by omega))
      (by intro i hi; simp only [peak]; omega) c
    have kc : Keeps b start := ⟨rfl,rfl⟩
    refine ⟨d,?_,((k.trans kc).trans fc).trans l⟩
    rw [show peak (0+1) v = v 0 by simp [peak]] at e
    simp only [value,evalTerm,bind,StateT.bind,h,Option.bind,guard,Int.ofNat_nonneg,
      ↓reduceIte,pure,StateT.pure]
    change ((evalTerm p f none [↑(0:Nat)] t start).bind _) = _
    rw [first]
    exact e

/-- Transfer an existing abstract loop proof through a concrete path
    simulation. At a live head the path must implement an allowed step.
    This lemma targets deterministic fragments only. -/
theorem simulate {S A R : Type} {m : Loop.Machine S A R} {post : R → Prop}
    (head : S → Frame → Prop) (exit : R → Frame → Prop)
    (visit : ∀ x u, head x u → m.safe x → m.guard x →
      ∃ a g sites, m.allowed x a ∧ Path p u g sites ∧ head (m.step x a) g)
    (leave : ∀ x u, head x u → m.safe x → ¬ m.guard x →
      ∃ g sites, Path p u g sites ∧ exit (m.answer x) g)
    {x : S} {k : Nat} (within : Loop.Within m post k x) (init : head x f) :
    ∃ r g sites, Path p f g sites ∧ exit r g ∧ post r := by
  induction k generalizing x f with
  | zero => exact False.elim within
  | succ k ih =>
    rw [Loop.Within] at within
    by_cases guard : m.guard x
    · obtain ⟨a,g,sites,ok,path,next⟩ := visit x f init within.1 guard
      obtain ⟨r,v,ts,tail,ex,good⟩ := ih ((within.2.1 guard).2 a ok) next
      exact ⟨_,_,_,path.thenDo tail,ex,good⟩
    · obtain ⟨g,sites,path,ex⟩ := leave x f init within.1 guard
      exact ⟨_,_,_,path,ex,within.2.2 guard⟩

end ORProof.Segment

run_cmd ORProof.audit `ORProof.Segment.readEach
run_cmd ORProof.audit `ORProof.Segment.accumulate
run_cmd ORProof.audit `ORProof.Segment.ceiling
run_cmd ORProof.audit `ORProof.Segment.total
run_cmd ORProof.audit `ORProof.Segment.peakZero
run_cmd ORProof.audit `ORProof.Segment.simulate
