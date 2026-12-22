namespace ORProof.CoverStack
open StackMachine Segment Indexed AllActions

variable {g : Matching.Graph} {score : Term} {s : Vec} {a i : Nat} {env : List Int}

theorem trialEdge : Rated (evalTerm (program g uncovered score) (trial (point g s a) 1 i)
    none env edge) ⟨1,0⟩ := ⟨↑i,fun _ => ⟨_,rfl,rfl,rfl⟩⟩

theorem extentRead : Measured (evalTerm (program g uncovered score) (trial (point g s a) 1 i)
    none env edges) (↑g.m) ⟨1,0⟩ := fun _ => ⟨_,rfl,rfl,rfl⟩

theorem trialSize : Rated (evalTerm (program g uncovered score) (trial (point g s a) 1 i)
    none env edges) ⟨1,0⟩ := ⟨_,extentRead⟩

theorem endpoint {j k : Nat} {v : Vec}
    (data : (inputs g)[k]? = some (cells g.m v))
    (hj : j < g.m) :
    Rated (evalTerm (program g uncovered score) (trial (point g s a) 1 i) none (↑j::env)
      (.index (.input k) (.localVar 0))) ⟨1,0⟩ := by
  refine ⟨↑(v j),?_⟩
  intro w
  simp [evalTerm,program,readCell,requireSome,modifyCounts,changeEvent,modify,guard,
    bind,StateT.bind,pure,StateT.pure,Option.bind,workStep,data,cells,hj]

theorem incident {k : Nat} {v : Vec}
    (data : (inputs g)[k]? = some (cells g.m v)) (hi : i < g.m) :
    Rated (evalTerm (program g uncovered score) (trial (point g s a) 1 i) none env
      (.index (.input k) edge)) ⟨2,0⟩ := by
  refine ⟨↑(v i),?_⟩
  intro w
  simp [edge,trial,point,frame,evalTerm,program,readCell,requireSome,modifyCounts,changeEvent,
    modify,guard,bind,StateT.bind,pure,StateT.pure,Option.bind,workStep,data,cells,hi]

theorem membership {j k : Nat} {v : Vec}
    (data : (inputs g)[k]? = some (cells g.m v)) (hj : j < g.m) (valid : v j < g.n) :
    Rated (evalTerm (program g uncovered score) (trial (point g s a) 1 i) none (↑j::env)
      (.index (.slot 0) (.index (.input k) (.localVar 0)))) ⟨2,0⟩ := by
  refine ⟨↑(s (v j)),?_⟩
  intro w
  simp [trial,point,frame,evalTerm,program,readCell,requireSome,modifyCounts,changeEvent,
    modify,guard,bind,StateT.bind,pure,StateT.pure,Option.bind,workStep,data,cells,hj,valid]

end ORProof.CoverStack
run_cmd ORProof.audit `ORProof.CoverStack.trialEdge
run_cmd ORProof.audit `ORProof.CoverStack.extentRead
run_cmd ORProof.audit `ORProof.CoverStack.trialSize
run_cmd ORProof.audit `ORProof.CoverStack.endpoint
run_cmd ORProof.audit `ORProof.CoverStack.incident
run_cmd ORProof.audit `ORProof.CoverStack.membership
namespace ORProof.CoverStack
open StackMachine Segment Indexed AllActions

/-- Keep arithmetic opaque to unification until each syntax constructor is matched. -/
macro "price_cover " g:ident : tactic => `(tactic| (
  apply Subtype.mk
  unfold Priced
  intro s a i hi _
  unfold value
  have leftData : (inputs $g)[2]? = some (cells ($g).m ($g).left) := rfl
  have rightData : (inputs $g)[3]? = some (cells ($g).m ($g).right) := rfl
  change Rated _ _
  repeat' first
    | exact ratedNum _
    | exact trialEdge
    | exact trialSize
    | (apply ratedBin; simp)
    | exact incident leftData hi
    | exact incident rightData hi
    | (apply ratedSum extentRead
       intro j hj
       have rightValid := ($g).valid j hj
       have leftValid := Nat.lt_trans (($g).distinct j hj) rightValid
       repeat' first
         | exact ratedNum _
         | exact trialEdge
         | exact trialSize
         | (apply ratedBin; simp)
         | exact incident leftData hi
         | exact incident rightData hi
         | exact endpoint leftData hj
         | exact endpoint rightData hj
         | exact membership leftData hj leftValid
         | exact membership rightData hj rightValid)
))

end ORProof.CoverStack
