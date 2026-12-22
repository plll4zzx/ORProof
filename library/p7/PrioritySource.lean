namespace ORProof.Priority

/-- Discharge the generated decision contract. Only reordering hypotheses
    and the arithmetic consequence of the two prefix bounds are needed. -/
theorem sourceOptimal : typedGoal := by
  intro a b c m
  obtain ⟨r,ok,⟨x,y,answer,x0,x7,xa,y0,y7,yb,cap,best⟩,_,unique⟩ := contract a b c
  refine ⟨r,ok,⟨x,y,answer,⟨⟨x0,x7⟩,⟨y0,y7⟩,xa,yb,cap⟩,?_⟩,unique⟩
  rintro u v ⟨⟨u0,u7⟩,⟨v0,v7⟩,ua,vb,uv⟩
  exact best u v u0 u7 ua v0 v7 vb uv

end ORProof.Priority
run_cmd ORProof.audit `ORProof.Priority.sourceOptimal
