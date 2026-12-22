/- Read after InPlace and StackSegment. Relate an indexed write pair to two
   mathematical arrays without fixing a program or a transition rule. -/
namespace ORProof.Segment
open StackMachine InPlace.Cells

def pair (s t : Nat) (row stride col left right : Term) :=
  [Update.mk s (some col) left,
   Update.mk t (some (.bin .add (.bin .mul row stride) col)) right]

variable {p : Program} {f : Frame} {proc : Proc} {bl : Block}

theorem paired {α β : Type} {s t m n i c : Nat} (ne : s ≠ t) (hi : i < n) (hc : c < m)
    {val : α → Int} {tag : β → Int} {vs : Nat → α} {ts : Nat → β}
    (hv : Represents f.locals s m val vs) (ht : Represents f.locals t (n*m) tag ts)
    {row stride col left right : Term} (x : α) (y : β)
    (whereAt : At p f proc bl) (inst : bl.instr = .update (pair s t row stride col left right))
    (r : Yields p f row (↑i)) (w : Yields p f stride (↑m)) (j : Yields p f col (↑c))
    (l : Yields p f left (val x)) (k : Yields p f right (tag y)) :
    ∃ e, Path p f {f with pc := bl.next, locals := e} [(f.proc,f.pc)] ∧
      Represents e s m val (fun u => if u = c then x else vs u) ∧
      Represents e t (n*m) tag (fun u => if u = i*m+c then y else ts u) ∧
      e.length = f.locals.length ∧ ∀ u, s ≠ u → t ≠ u → e[u]? = f.locals[u]? := by
  obtain ⟨xs,sx,lx,ax⟩ := hv
  obtain ⟨ys,ty,ly,ay⟩ := ht
  have bound := InPlace.address hi hc
  let e := f.locals.set s (some (xs.set c (val x)))
  refine ⟨e.set t (some (ys.set (i*m+c) (tag y))), ?_, ?_, ?_, ?_, ?_⟩
  · apply single whereAt
    intro st rest
    obtain ⟨a,ha,ka⟩ := j (startWork f rest)
    obtain ⟨b,hb,kb⟩ := l a
    obtain ⟨d,hd,kd⟩ := r b
    obtain ⟨q,hq,kq⟩ := w d
    obtain ⟨z,hz,kz⟩ := j q
    obtain ⟨v,he,ke⟩ := k z
    have keep := ((((ka.trans kb).trans kd).trans kq).trans kz).trans ke
    have old := prepare_pair ha hb hd hq hz he s t
    have dis : ([(s,some c,val x),(t,some (i*m+c),tag y)] : List Write).map
        (fun w => (w.1,w.2.1)) |>.Nodup := by simp [ne]
    exact ⟨_,perform_update inst old dis
      (commit_pair sx ty ne (lx.symm ▸ hc) (ly.symm ▸ bound) _ _ _) st rest proc,keep.1,keep.2⟩
  · exact (replaced sx lx ax hc x).frame (Ne.symm ne) _
  · apply replaced _ ly ay bound
    simp [e,List.getElem?_set,ne,ty]
  · simp [e]
  · intro u su tu
    simp [e,List.getElem?_set,su,tu]

end ORProof.Segment
namespace ORProof.Segment
open StackMachine InPlace.Cells

variable {p : Program} {f : Frame} {proc : Proc} {bl : Block}

/-- An indexed cell and a scalar are written together, using the same
    pre-state for the index, the new value and the scalar update. -/
theorem mixed {s t i : Nat} {a x y : Int} {xs : Cell} (ne : s ≠ t)
    (pos : i < xs.length) (row : f.locals[s]? = some (some xs))
    (old : f.locals[t]? = some (some [a])) {idx lhs rhs : Term}
    (pc : At p f proc bl) (inst : bl.instr = .update [⟨s,some idx,lhs⟩,⟨t,none,rhs⟩])
    (index : Yields p f idx (↑i)) (left : Yields p f lhs x) (right : Yields p f rhs y) :
    Path p f {f with
      pc := bl.next
      locals := (f.locals.set s (some (xs.set i x))).set t (some [y])} [(f.proc,f.pc)] := by
  apply single pc
  intro st rest
  obtain ⟨b,hb,kb⟩ := index (startWork f rest)
  obtain ⟨d,hd,kd⟩ := left b
  obtain ⟨z,hz,kz⟩ := right d
  have keep := (kb.trans kd).trans kz
  have h₁ := InPlace.Cells.indexed hb hd s
  have h₂ : prepare p f ⟨t,none,rhs⟩ d = some ((t,none,y),z) := by
    simp [prepare,Option.mapM,bind,StateT.bind,hz,pure,StateT.pure]
  have bt := (List.getElem?_eq_some_iff.mp old).choose
  let mid := f.locals.set s (some (xs.set i x))
  have read : mid[t]? = some (some [a]) := by simp [mid,List.getElem?_set,ne,old]
  have last (w : Work) : commit mid (t,none,y) w =
      some (mid.set t (some [y]),{w with counts := {w.counts with writes := w.counts.writes+1}}) := by
    have inside : t < mid.length := by simp [mid,bt]
    simp [commit,put,read,inside,bind,StateT.bind,guard,pure,StateT.pure,requireSome]
    rfl
  have pre : [Update.mk s (some idx) lhs,Update.mk t none rhs].mapM (prepare p f)
      (startWork f rest) = some ([(s,some i,x),(t,none,y)],z) := by
    simp only [List.mapM_cons,List.mapM_nil,bind,StateT.bind,Option.bind,h₁,h₂]
    rfl
  let w := logWrites z [(s,some i,x),(t,none,y)]
  have changes : [(s,some i,x),(t,none,y)].foldlM commit f.locals w =
      some (mid.set t (some [y]),{bump w with counts := {(bump w).counts with writes := (bump w).counts.writes+1}}) := by
    simp only [List.foldlM_cons,List.foldlM_nil,bind,StateT.bind,commit_index row pos,Option.bind]
    unfold mid at last
    rw [last]
    rfl
  exact ⟨_,perform_update inst pre (by simp) changes st rest proc,keep.1,keep.2⟩

end ORProof.Segment
run_cmd ORProof.audit `ORProof.Segment.paired
run_cmd ORProof.audit `ORProof.Segment.mixed
