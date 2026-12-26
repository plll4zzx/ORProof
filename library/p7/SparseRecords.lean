/- Indented ASCII records with explicit runs of spaces. A pair (k,w) denotes
   k+1 spaces followed by w. The empty word represents trailing spaces.
   Every proposed record is bound to the original byte vector separately. -/
namespace ORProof.SparseRecords
open ORProof.SparseBytes ORProof.SparseBlocks

abbrev Record := List (Nat × String)

def text : Record → List Char
  | [] => []
  | (k,w)::r => ' ' :: (List.replicate k ' ' ++ (w.toList ++ text r))

def words (r : Record) := (r.map Prod.snd).filter (· != "")

def legal (r : Record) : Bool :=
  r.all fun p => p.2.toList.all fun c => decide (33 ≤ c.toNat ∧ c.toNat ≤ 126)

private theorem printable (r : Record) (ok : legal r = true) :
    ∀ c ∈ text r, 32 ≤ c.toNat ∧ c.toNat ≤ 126 := by
  induction r with
  | nil => simp [text]
  | cons pair r ih =>
    rcases pair with ⟨k,w⟩
    simp only [legal,List.all_cons,Bool.and_eq_true] at ok
    intro c hc
    simp only [text,List.mem_cons,List.mem_append] at hc
    rcases hc with rfl | hc | hc | hc
    · decide
    · have := (List.mem_replicate.mp hc).2
      subst c
      decide
    · have := of_decide_eq_true (List.all_eq_true.mp ok.1 c hc)
      exact ⟨Nat.le_trans (by decide : 32 ≤ 33) this.1, this.2⟩
    · exact ih ok.2 c hc

private theorem field (sep : Char) (xs acc tail : List Char) (h : ∀ c ∈ xs, c ≠ sep) :
    RawMps.fields sep acc (xs ++ tail) =
    RawMps.fields sep (xs.reverse ++ acc) tail := by
  induction xs generalizing acc with
  | nil => simp
  | cons c cs ih =>
    have ne := h c (by simp)
    simp [RawMps.fields,ne,ih _ (fun d hd => h d (by simp [hd]))]

private theorem spaces (k : Nat) (tail : List Char) :
    (RawMps.fields ' ' [] (List.replicate k ' ' ++ tail)).filter (· != "") =
    (RawMps.fields ' ' [] tail).filter (· != "") := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,RawMps.fields]
    simp [ih]

private theorem separate (w : String) (r : Record) :
    (RawMps.fields ' ' w.toList.reverse (text r)).filter (· != "") =
    (if w != "" then [w] else []) ++
      (RawMps.fields ' ' [] (text r)).filter (· != "") := by
  cases r with
  | nil =>
    by_cases hw : w = "" <;> simp [text,RawMps.fields,List.filter_cons,hw]
  | cons pair r =>
    rcases pair with ⟨k,t⟩
    by_cases hw : w = "" <;> simp [text,RawMps.fields,List.filter_cons,hw]

private theorem parsed (r : Record) (ok : legal r = true) :
    (RawMps.fields ' ' [] (text r)).filter (· != "") = words r := by
  induction r with
  | nil => rfl
  | cons pair r ih =>
    rcases pair with ⟨k,w⟩
    simp only [legal,List.all_cons,Bool.and_eq_true] at ok
    have clean : ∀ c ∈ w.toList, c ≠ ' ' := by
      rintro c hc rfl
      have := of_decide_eq_true (List.all_eq_true.mp ok.1 ' ' hc)
      exact (by decide : ¬ 33 ≤ ' '.toNat) this.1
    rw [text,RawMps.fields]
    simp only [beq_self_eq_true,if_true,List.filter_cons]
    change (RawMps.fields ' ' [] (List.replicate k ' ' ++ (w.toList ++ text r))).filter (· != "") = _
    rw [spaces,field _ _ _ _ clean,List.append_nil,separate,ih ok.2]
    by_cases hw : w = "" <;> simp [words,List.filter_cons,hw]

def rowBytes (r : Record) := (text r).map Char.toNat

theorem line (r : Record) (ok : legal r = true) :
    lex (rowBytes r) = .ok [words r] := by
  have pr := printable r ok
  have good : (rowBytes r).all (fun n => n == 10 || n == 13 || (32 ≤ n && n ≤ 126)) = true := by
    simp only [rowBytes,List.all_map,List.all_eq_true,Function.comp_apply]
    intro c hc
    simp [(pr c hc).1,(pr c hc).2]
  have none (d : Char) (hd : d.toNat < 32) : ∀ c ∈ text r, c ≠ d := by
    intro c hc e
    have := (pr c hc).1
    subst c
    exact Nat.not_lt_of_ge this hd
  have keep : (text r).filter (· != '\r') = text r :=
    List.filter_eq_self.mpr (fun c hc => by simp [none '\r' (by decide) c hc])
  have plain : (text r).head? ≠ some '*' := by
    cases r with
    | nil => decide
    | cons a r => rcases a with ⟨k,w⟩; simp [text]
  have back : (rowBytes r).map Char.ofNat = text r := by
    simp [rowBytes,List.map_map,Function.comp_def]
  simp [lex,good,back]
  apply congrArg (@Except.ok String _)
  unfold RawMps.tokenize
  change ((RawMps.fields '\n' [] (text r)).filter _).map _ = _
  have single := field '\n' (text r) [] [] (none '\n' (by decide))
  simp [RawMps.fields] at single
  rw [single]
  simp [plain,RawMps.tokens,keep,parsed r ok]

def bytes : List Record → List Nat
  | [] => []
  | [r] => rowBytes r
  | r :: s :: rs => link (rowBytes r) (bytes (s::rs))

theorem scan (rs : List Record) (nonempty : rs ≠ []) (ok : rs.all legal = true) :
    lex (bytes rs) = .ok (rs.map words) := by
  induction rs with
  | nil => contradiction
  | cons r rs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    cases rs with
    | nil => exact line r ok.1
    | cons s rs => exact tokenJoin _ _ _ _ (line r ok.1) (ih (by simp) ok.2)

end ORProof.SparseRecords
