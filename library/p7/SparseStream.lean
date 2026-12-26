namespace ORProof.SparseStream
open ORProof.RawMps

private def blank (phase : Phase) (dir : String) : SectionState :=
  ⟨phase,⟨dir,[],[],[],[]⟩⟩

private def extend (s d : SectionState) : SectionState :=
  ⟨d.phase,⟨d.data.direction,d.data.rows ++ s.data.rows,d.data.cols ++ s.data.cols,
    d.data.rhs ++ s.data.rhs,d.data.bounds ++ s.data.bounds⟩⟩

private theorem shift (s d : SectionState) (t : List String) :
    sectionParser.step (extend s d) t = (sectionParser.step d t).map (extend s) := by
  simp only [sectionParser, extend]
  split <;> rfl

private theorem shiftMany (s d : SectionState) (ts : List (List String)) :
    ts.foldlM sectionParser.step (extend s d) =
      (ts.foldlM sectionParser.step d).map (extend s) := by
  induction ts generalizing d with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldlM_cons, List.foldlM_cons, shift]
    cases sectionParser.step d t with
    | error => rfl
    | ok a => exact ih a

private def emptyCols : Cols := ⟨[],.empty,.empty,false⟩

/- No records from prior windows are needed. The two flags freeze the
   dictionaries used to interpret columns, RHS entries and bounds. -/
structure Cursor where
  phase : Phase
  dir : String
  rules : Rules
  cols : Cols
  vals : ValueState
  lim : LimitState
  locked : Bool
  bounded : Bool
  deriving Lean.ToExpr, DecidableEq

def initial : Cursor :=
  ⟨.name,"minimize",ruleParser.start,emptyCols,(valueParser ruleParser.start).start,
    (limitParser emptyCols).start,false,false⟩

private def next (q : Cursor) (d : SectionState) (r : Rules) (c : Cols)
    (v : ValueState) (b : LimitState) : Cursor :=
  ⟨d.phase,d.data.direction,r,c,v,b,
    q.locked || !d.data.cols.isEmpty || !d.data.rhs.isEmpty,
    q.bounded || !d.data.bounds.isEmpty⟩

def feed (q : Cursor) (ts : List (List String)) : Except String Cursor := do
  let d ← ts.foldlM sectionParser.step (blank q.phase q.dir)
  let a := d.data
  if q.locked && !a.rows.isEmpty then throw "late rows"
  if q.bounded && !a.cols.isEmpty then throw "late columns"
  let r ← a.rows.reverse.foldlM ruleParser.step q.rules
  let c ← a.cols.reverse.foldlM (addColumn r.names) q.cols
  let v ← a.rhs.reverse.foldlM (valueParser r).step q.vals
  let b ← a.bounds.reverse.foldlM (limitParser c).step
    (if q.bounded then q.lim else (limitParser c).start)
  return next q d r c v b

def finish (q : Cursor) : Except String Layout := do
  let s ← sectionParser.finish (blank q.phase q.dir)
  let r ← ruleParser.finish q.rules
  if q.cols.marked then throw "missing end marker"
  makeLayout s r q.cols q.vals.values q.lim.limits

private structure Agrees (s : SectionState) (q : Cursor) : Prop where
  phase : s.phase = q.phase
  dir : s.data.direction = q.dir
  rows : s.data.rows.reverse.foldlM ruleParser.step ruleParser.start = .ok q.rules
  cols : readCols q.rules s.data.cols.reverse = .ok q.cols
  vals : s.data.rhs.reverse.foldlM (valueParser q.rules).step (valueParser q.rules).start =
    .ok q.vals
  lim : s.data.bounds.reverse.foldlM (limitParser q.cols).step (limitParser q.cols).start =
    .ok q.lim
  early : q.locked = false → s.data.cols = [] ∧ s.data.rhs = []
  noBounds : q.bounded = false → s.data.bounds = []

def Prefix (ts : List (List String)) (q : Cursor) : Prop :=
  ∃ s, ts.foldlM sectionParser.step sectionParser.start = .ok s ∧ Agrees s q

theorem start : Prefix [] initial :=
  ⟨sectionParser.start,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩

private theorem joinFold {α : Type} {f : α → List String → Except String α}
    {x y z : α} {xs ys : List (List String)}
    (h : xs.reverse.foldlM f x = .ok y) (g : ys.reverse.foldlM f y = .ok z) :
    (ys ++ xs).reverse.foldlM f x = .ok z := by
  rw [List.reverse_append,List.foldlM_append,h]
  exact g

private theorem bindOK {α β : Type} {x : Except String α} {f : α → Except String β}
    {y : β} (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,h⟩

theorem advance {xs ts : List (List String)} {q out : Cursor}
    (before : Prefix xs q) (edge : feed q ts = .ok out) : Prefix (xs ++ ts) out := by
  obtain ⟨s,hs,h⟩ := before
  unfold feed at edge
  obtain ⟨d,hd,e⟩ := bindOK edge
  dsimp only at e
  split at e
  · contradiction
  rename_i lock
  split at e
  · contradiction
  rename_i bound
  simp only [pure_bind] at e
  obtain ⟨r,hr,e⟩ := bindOK e
  obtain ⟨c,hc,e⟩ := bindOK e
  obtain ⟨v,hv,e⟩ := bindOK e
  obtain ⟨b,hb,e⟩ := bindOK e
  change Except.ok (ε := String) (next q d r c v b) = .ok out at e
  cases Except.ok.inj e
  refine ⟨extend s d,?_,rfl,rfl,joinFold h.rows hr,?_,?_,?_,?_,?_⟩
  · rw [List.foldlM_append,hs]
    change ts.foldlM sectionParser.step s = _
    have eq := shiftMany s (blank q.phase q.dir) ts
    rw [hd] at eq
    have init : extend s (blank q.phase q.dir) = s := by rw [← h.phase,← h.dir]; rfl
    rw [init] at eq
    exact eq
  · apply joinFold _ hc
    cases hl : q.locked with
    | false =>
      have eq := h.cols
      rw [(h.early hl).1] at eq ⊢
      exact eq
    | true =>
      simp [hl] at lock
      rw [lock] at hr
      cases Except.ok.inj (show Except.ok (ε := String) q.rules = .ok r from hr)
      exact h.cols
  · apply joinFold _ hv
    cases hl : q.locked with
    | false =>
      have eq := h.vals
      rw [(h.early hl).2] at eq ⊢
      exact eq
    | true =>
      simp [hl] at lock
      rw [lock] at hr
      cases Except.ok.inj (show Except.ok (ε := String) q.rules = .ok r from hr)
      exact h.vals
  · apply joinFold _ hb
    cases hl : q.bounded with
    | false => rw [h.noBounds hl]; rfl
    | true =>
      simp [hl] at bound
      rw [bound] at hc
      cases Except.ok.inj (show Except.ok (ε := String) q.cols = .ok c from hc)
      exact h.lim
  · simp [next,extend]
    intro a b c
    exact ⟨⟨b,(h.early a).1⟩,c,(h.early a).2⟩
  · simp [next,extend]
    intro a b
    exact ⟨b,h.noBounds a⟩

theorem close {xs : List (List String)} {q : Cursor} (h : Prefix xs q) :
    assemble xs = finish q := by
  obtain ⟨s,hs,a⟩ := h
  have hr : readRules s.data.rows.reverse = ruleParser.finish q.rules := by
    unfold readRules Parser.run
    rw [a.rows]
    rfl
  have hv : readValues q.rules s.data.rhs.reverse = .ok q.vals.values := by
    unfold readValues Parser.run
    rw [a.vals]
    rfl
  have hb : readLimits q.cols s.data.bounds.reverse = .ok q.lim.limits := by
    unfold readLimits Parser.run
    rw [a.lim]
    rfl
  unfold assemble sections Parser.run finish
  rw [hs,← a.phase,← a.dir]
  cases s with
  | mk p data =>
    cases p <;> try rfl
    let d : Sections := ⟨data.direction,data.rows.reverse,data.cols.reverse,
      data.rhs.reverse,data.bounds.reverse⟩
    change (do
      let r ← readRules data.rows.reverse
      let c ← readCols r data.cols.reverse
      if c.marked then throw "missing end marker"
      let v ← readValues r data.rhs.reverse
      let b ← readLimits c data.bounds.reverse
      makeLayout d r c v b) = _
    dsimp only at hr hv hb
    rw [hr]
    have hc := a.cols
    dsimp only at hc
    cases he : ruleParser.finish q.rules with
    | error msg =>
      simp only [Bind.bind,Except.bind,sectionParser,blank,Pure.pure,he]
      rfl
    | ok r =>
      have names : r.names = q.rules.names := by
        simp only [ruleParser] at he
        split at he
        · contradiction
        · cases Except.ok.inj (show Except.ok (ε := String)
            {q.rules with rules := q.rules.rules.reverse} = .ok r from he)
          rfl
      have cr : readCols r data.cols.reverse = .ok q.cols := by
        unfold readCols; rw [names]; exact hc
      have vr : readValues r data.rhs.reverse = .ok q.vals.values := by
        have eq : valueParser r = valueParser q.rules := by unfold valueParser; rw [names]
        unfold readValues; rw [eq]; exact hv
      simp only [Bind.bind,Except.bind,sectionParser,blank,Pure.pure,he,cr,vr,hb]
      rfl

/- Binary joins follow the same shape as tokenJoin. They do not need to
   reduce a list of all preceding records at every checkpoint. -/
def Segment (ts : List (List String)) (q p : Cursor) : Prop :=
  ∀ xs, Prefix xs q → Prefix (xs ++ ts) p

theorem one {ts : List (List String)} {q p : Cursor} (h : feed q ts = .ok p) :
    Segment ts q p := fun _ hx => advance hx h

theorem join {xs ys : List (List String)} {q r p : Cursor}
    (a : Segment xs q r) (b : Segment ys r p) : Segment (xs ++ ys) q p := by
  intro pre h
  rw [← List.append_assoc]
  exact b _ (a _ h)

theorem decodeStream {bs : List Nat} {ts : List (List String)} {q : Cursor}
    {m : SparseBytes.Model} (scan : SparseBytes.lex bs = .ok ts) (steps : Segment ts initial q)
    (endState : (finish q >>= SparseBytes.compile) = .ok m) :
    SparseBytes.decode bs = .ok m := by
  unfold SparseBytes.decode
  rw [scan]
  change (assemble ts >>= SparseBytes.compile) = _
  rw [close (xs := ts) (steps [] start)]
  exact endState

open ORProof.SparseBytes

def emptyMatrix : Coefficients := ⟨.empty,[],1⟩

/- Disjoint slices can be checked independently. The shared endpoint and
   the starting index are part of the type of the composition theorem. -/
def Columns (l : Layout) (i k : Nat) (a b : Coefficients) : Prop :=
  (((entries l).drop i).take k).foldl insertColumn a = b

theorem appendColumns {l : Layout} {i j k : Nat} {a b c : Coefficients}
    (left : Columns l i j a b) (right : Columns l (i+j) k b c) :
    Columns l i (j+k) a c := by
  unfold Columns at *
  rw [List.take_add,List.foldl_append,List.drop_drop,left,right]

theorem closeColumns {q : Cursor} {l : Layout} {n : Nat} {c : Coefficients} {m : Model}
    (layoutOK : finish q = .ok l) (built : Columns l 0 n emptyMatrix c)
    (extent : l.columns.length = n ∧ l.variables.length = n)
    (direction : l.direction = "minimize") (final : makeModel l c = m) :
    (finish q >>= SparseBytes.compile) = .ok m := by
  have len : (entries l).length = n := by simp [entries,extent.1,extent.2]
  unfold Columns at built
  rw [List.drop_zero, List.take_of_length_le (Nat.le_of_eq len)] at built
  have h : coefficients l = c := built
  rw [layoutOK]
  change SparseBytes.compile l = .ok m
  simp [SparseBytes.compile,direction,h,final]
  rfl

/- The elaborator proposes one state per window, independent of the
   smaller byte fragments. The kernel checks every edge and both lengths. -/
structure Proposal where
  states : List Cursor
  layout : Layout
  matrices : List Coefficients
  model : Model
  deriving Lean.ToExpr

def Proposal.atStep (p : Proposal) (i : Nat) : Cursor := p.states[i]?.getD initial

def Proposal.matrix (p : Proposal) (i : Nat) : Coefficients :=
  p.matrices[i]?.getD emptyMatrix

open Lean in
elab "streamProposal " width:num chunks:str,+ : term => do
  let size := width.getNat
  if size == 0 then throwError "empty matrix window"
  let mut q := initial
  let mut states := []
  for chunk in chunks.getElems do
    match feed q (tokenize chunk.getString) with
    | .error msg => throwError "stream checkpoint: {msg}"
    | .ok state =>
      q := state
      states := state :: states
  let .ok l := finish q | throwError "invalid final cursor"
  let mut c := emptyMatrix
  let mut matrices := []
  let mut rest := entries l
  while !rest.isEmpty do
    c := (rest.take size).foldl insertColumn c
    matrices := c :: matrices
    rest := rest.drop size
  let p := Proposal.mk states.reverse l matrices.reverse (makeModel l c)
  return Lean.ShareCommon.shareCommon (toExpr p)

end ORProof.SparseStream
