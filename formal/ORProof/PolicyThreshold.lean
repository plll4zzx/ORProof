import ORProof.PolicyTotal

namespace ORProof.Queue.Policy
open Enclosure

/- The open one-coordinate frontier at the last available tick. Both
   region orders and both axis choices coincide on this first split. -/
def exampleModel : Model := ⟨.coord 0, .truth true, false⟩
def exampleBox : Box := [(0,1)]
def pair : List Region := [exampleModel.annotate [(0,0)],exampleModel.annotate [(1,1)]]

def stranded (p : Plan) : Trace :=
  [(0,.start),(1,.loop true 3),(2,.test false),(4,.test false),(6,.focus 0),
   (7,.test false),(9,.test false),(11,.test false),(13,.split 0 pair 2 2),
   (1,.loop true 2),(2,.test false),(4,.test (decide (0 < p.reserve)))]

def waiting (p : Plan) : State :=
  ⟨if 0 < p.reserve then 5 else 6,12,pair,none,none,some 2,none⟩

private theorem tiny :
    ∀ (tail last : Bool) (reserve : Fin 9),
      let p : Plan := ⟨tail,last,reserve.val⟩
      run p.code 12 (initial (exampleModel.annotate exampleBox) 0) (stranded p) = some (waiting p) := by
  decide +kernel

theorem counterexample (p : Plan) (small : p.reserve < 9) :
    run p.code 12 (initial (exampleModel.annotate exampleBox) 0) (stranded p) = some (waiting p) ∧
    Exact exampleModel (stranded p) ∧ (waiting p).used = 12 ∧ (waiting p).stopped = none := by
  refine ⟨tiny p.tail p.last ⟨p.reserve,small⟩,?_,rfl,rfl⟩
  intro r hr
  change r ∈ pair at hr
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl <;> rfl

def NoExit (code : List Op) :=
  ∀ es t, Exact exampleModel es →
    run code 12 (initial (exampleModel.annotate exampleBox) 0) es = some t → t.stopped = none

theorem noExit (p : Plan) (small : p.reserve < 9) : NoExit p.code := by
  intro es t labels ran
  by_cases stop : t.stopped = none
  · exact stop
  obtain ⟨h,a,clock,active⟩ := counterexample p small
  obtain ⟨more,_,tail⟩ := extend a labels h ran stop
  cases more with
  | nil =>
    have eq := Option.some.inj tail
    exact eq ▸ active
  | cons e es =>
    cases e
    simp [run,clock] at tail

theorem threshold (p : Plan) : Complete p.code p.reserve ↔ 9 ≤ p.reserve := by
  constructor
  · intro family
    by_cases h : 9 ≤ p.reserve
    · exact h
    obtain ⟨es,t,ran,cert,_⟩ := family exampleModel exampleBox 12 (by simp [Well,exampleBox]) (by decide)
    have openState := noExit p (by omega) es t cert.labels ran
    rcases cert.result with ⟨closed,_⟩ | ⟨paused,_⟩
    · simp [closed] at openState
    · simp [paused] at openState
  · exact complete p

end ORProof.Queue.Policy
