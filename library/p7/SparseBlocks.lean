/- This extension is appended to the checked sparse library by the generator. -/
namespace ORProof.SparseBlocks
open ORProof.SparseDual ORProof.SparseBytes

-- A split removes exactly one LF, which is restored at this join.
def link (a b : List Nat) := a ++ 10 :: b

theorem linesJoin (a b acc : List Char) :
    RawMps.fields '\n' acc (a ++ '\n' :: b) =
    RawMps.fields '\n' acc a ++ RawMps.fields '\n' [] b := by
  induction a generalizing acc with
  | nil => simp [RawMps.fields]
  | cons c cs ih =>
    simp only [List.cons_append,RawMps.fields]
    split <;> simp [ih]

theorem tokenJoin (a b : List Nat) (s t : List (List String))
    (ha : lex a = .ok s) (hb : lex b = .ok t) :
    lex (link a b) = .ok (s ++ t) := by
  unfold lex at *
  let good := fun n : Nat => n == 10 || n == 13 || (32 ≤ n && n ≤ 126)
  have step (l : List Nat) (v : List (List String))
      (h : lex l = .ok v) : l.all good = true ∧
        RawMps.tokenize (String.mk (l.map Char.ofNat)) = v := by
    unfold lex at h
    by_cases e : l.all good = true
    · exact ⟨e,by unfold good at e; simp [e] at h; exact Except.ok.inj h⟩
    · unfold good at e
      simp [e] at h
      contradiction
  obtain ⟨aa,rfl⟩ := step a s ha
  obtain ⟨bb,rfl⟩ := step b t hb
  have ok : (link a b).all good = true := by
    simp only [link,List.all_append,List.all_cons,aa,bb]
    rfl
  unfold good at ok
  simp [ok]
  apply congrArg (@Except.ok String _)
  simp only [RawMps.tokenize,link,List.map_append,List.map_cons]
  change List.map _ (List.filter _ (RawMps.fields '\n' [] (a.map Char.ofNat ++ '\n' :: b.map Char.ofNat))) = _
  rw [linesJoin,List.filter_append,List.map_append]
  rfl

-- inRow and outRow are explicit polynomials on the SAME valuation.
-- Cancellation is valid only where both children have the same boundary.
structure Piece (x : Point) (k : Int) (rs : Rows) (c inRow outRow : Row)
    (b u : Int) : Prop where
  primal : holds x rs = true
  value : dot x c = u
  dual : ∀ y, holds y rs = true →
    b*y 0 + dot y outRow ≤ k*dot y c + dot y inRow

theorem leaf (x : Point) (k : Int) (rs : Rows) (c i o : Row) (b u : Int)
    (p : holds x rs = true) (v : dot x c = u)
    (balance : splitZero 20 1 ((0,-b)::(scale k c ++ i ++ scale (-1) o ++ total rs)) = true) :
    Piece x k rs c i o b u := by
  refine ⟨p,v,?_⟩
  intro y h
  have e := vanishes y 20 1 _ balance
  rw [dot,append,append,append,scaled,scaled,Int.neg_mul] at e
  have := weighted y rs h
  omega

theorem merge {x : Point} {k : Int} {r s : Rows} {c d i m o : Row} {a b u v : Int}
    (l : Piece x k r c i m a u) (h : Piece x k s d m o b v) :
    Piece x k (r ++ s) (c ++ d) i o (a+b) (u+v) := by
  refine ⟨join l.primal h.primal,by rw [append,l.value,h.value],?_⟩
  intro y ok
  have both : holds y r = true ∧ holds y s = true := by simpa [holds] using ok
  have := l.dual y both.1
  have := h.dual y both.2
  rw [Int.add_mul,append,Int.mul_add]
  omega

theorem finish {x : Point} {k : Int} {rs : Rows} {c : Row} {b u : Int}
    (piece : Piece x k rs c [] [] b u) (one : x 0 = 1) (z : Int)
    (pos : 0 < k) (cut : k*(z-1) < b) :
    valid true rs x ∧ dot x c = u ∧ ∀ y, valid true rs y → z ≤ dot y c := by
  refine ⟨⟨by omega,fun _ => one,piece.primal⟩,piece.value,?_⟩
  intro y h
  have e := piece.dual y h.2.2
  rw [h.2.1 rfl,Int.mul_one,dot] at e
  apply Classical.byContradiction
  intro bad
  have := Int.mul_le_mul_of_nonneg_left (show dot y c ≤ z-1 by omega) (Int.le_of_lt pos)
  omega

theorem equalPrice (c d : Row) (eq : splitZero 20 1 (c ++ scale (-1) d) = true) :
    ∀ y, dot y c = dot y d := by
  intro y
  have := vanishes y 20 1 _ eq
  rw [append,scaled] at this
  omega

theorem original {x : Point} {k : Int} {rs : Rows} {c : Row} {b u : Int}
    (piece : Piece x k rs c [] [] b u) (one : x 0 = 1) (z : Int)
    (pos : 0 < k) (cut : k*(z-1) < b)
    (bs : List Nat) (m : Model) (src : decode bs = .ok m)
    (rows : rs.map Prod.snd = m.rows) (price : ∀ y, dot y c = dot y m.objective) :
    ∃ t, decode bs = .ok t ∧ Feasible t x ∧ dot x t.objective = u ∧
      ∀ y, Feasible t y → z ≤ dot y t.objective := by
  obtain ⟨ok,cost,bound⟩ := finish piece one z pos cut
  refine ⟨m,src,(semantic m rs rows x).mp ok,(price x).symm.trans cost,?_⟩
  intro y h
  rw [← price]
  exact bound y ((semantic m rs rows y).mpr h)


-- A cut is available only after proving it from the original row space.
def bare (rs : Rows) : Model := ⟨[],rs.map Prod.snd,[]⟩
def Derived (base extra : Rows) : Prop :=
  ∀ y, valid true base y → holds y extra = true

theorem single (rs : Rows) (ids : List (Nat × Nat)) (c : Row) (w : Nat)
    (ok : cert (pick (bare rs) ids) c 2 (-3) = true) :
    Derived rs [(w,(0,-1)::scale (-1) c)] := by
  intro y h
  have f := (semantic (bare rs) rs rfl y).mp h
  have v := derive (bare rs) ids c 2 (-3) (-1) ok (by decide) (by decide) y f
  simpa [holds] using v

theorem union {base a b : Rows} (p : Derived base a) (q : Derived base b) :
    Derived base (a ++ b) := fun y h => join (p y h) (q y h)

theorem discharge {x : Point} {k : Int} {rs es : Rows} {c : Row} {b u : Int}
    (p : Piece x k (rs ++ es) c [] [] b u)
    (h : Derived rs es) (one : x 0 = 1) (z : Int)
    (pos : 0 < k) (cut : k*(z-1) < b) :
    valid true rs x ∧ dot x c = u ∧ ∀ y, valid true rs y → z ≤ dot y c := by
  obtain ⟨⟨xp,xi,both⟩,cost,bound⟩ := finish p one z pos cut
  have ok : holds x rs = true ∧ holds x es = true := by simpa [holds] using both
  exact ⟨⟨xp,xi,ok.1⟩,cost,fun y hy => bound y ⟨hy.1,hy.2.1,join hy.2.2 (h y hy)⟩⟩

theorem recover {x : Point} {rs : Rows} {c : Row} {z u : Int}
    (interval : valid true rs x ∧ dot x c = u ∧ ∀ y, valid true rs y → z ≤ dot y c)
    (bs : List Nat) (m : Model) (src : decode bs = .ok m)
    (rows : rs.map Prod.snd = m.rows) (price : ∀ y, dot y c = dot y m.objective) :
    ∃ t, decode bs = .ok t ∧ Feasible t x ∧ dot x t.objective = u ∧
      ∀ y, Feasible t y → z ≤ dot y t.objective := by
  obtain ⟨ok,cost,bound⟩ := interval
  refine ⟨m,src,(semantic m rs rows x).mp ok,(price x).symm.trans cost,?_⟩
  intro y h
  rw [← price]
  exact bound y ((semantic m rs rows y).mpr h)

end ORProof.SparseBlocks
