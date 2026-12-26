import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/- Cost lower bounds on a connected design with at most |U|-1 edges.
   Vertices need no ordering. Store either orientation of each edge. -/
namespace ORProof.TreeCover
open Finset
variable {V : Type} [DecidableEq V]
abbrev Edges (V : Type) := Finset (V × V)

def Joins (e : V × V) (a b : V) := e = (a,b) ∨ e = (b,a)

inductive Tree : V → Finset V → Edges V → Prop where
  | leaf (r : V) : Tree r {r} ∅
  | join {r v A B F G e} : Tree r A F → Tree v B G → Disjoint A B →
      Joins e r v → Tree r (A ∪ B) (insert e (F ∪ G))

variable {r v a b : V} {A B U : Finset V} {F G E : Edges V} {e : V × V}

theorem Tree.root (t : Tree r A F) : r ∈ A := by
  induction t with
  | leaf => simp
  | join _ _ _ _ ih _ => exact mem_union_left _ ih

theorem Tree.ends (t : Tree r A F) (he : e ∈ F) : e.1 ∈ A ∧ e.2 ∈ A := by
  induction t with
  | leaf => simp at he
  | join l h _ j il ir =>
    rcases mem_insert.mp he with rfl | he
    · rcases j with rfl | rfl <;> simp [l.root,h.root]
    rcases mem_union.mp he with m | m
    · exact ⟨mem_union_left _ (il m).1,mem_union_left _ (il m).2⟩
    · exact ⟨mem_union_right _ (ir m).1,mem_union_right _ (ir m).2⟩

theorem Tree.extend (t : Tree r A F) (ha : a ∈ A) (hb : b ∉ A) (j : Joins e a b) :
    Tree r (insert b A) (insert e F) := by
  induction t with
  | leaf x =>
    have eq := mem_singleton.mp ha
    subst a
    have un : ({x} : Finset V) ∪ {b} = insert b {x} := by ext; simp [or_comm]
    simpa [un] using Tree.join (.leaf x) (.leaf b) (by simpa [ne_comm] using hb) j
  | @join x y S T H K f l h d link il ir =>
    simp only [mem_union,not_or] at hb
    rcases mem_union.mp ha with m | m
    · rw [← insert_union,insert_comm,← insert_union]
      exact Tree.join (il m hb.1) h (by simpa using And.intro hb.2 d) link
    · rw [← union_insert,insert_comm,← union_insert]
      exact Tree.join l (ir m hb.2) (by simpa using And.intro hb.1 d) link

def Connected (U : Finset V) (E : Edges V) :=
  ∀ S ⊆ U, S.Nonempty → S ≠ U →
    ∃ a ∈ S, ∃ b ∈ U, b ∉ S ∧ ∃ e ∈ E, Joins e a b

theorem grow (c : Connected U E) (t : Tree r A F) (s : A ⊆ U) (f : F ⊆ E)
    (fuel : Nat) (n : U.card ≤ A.card + fuel) : ∃ H ⊆ E, Tree r U H := by
  induction fuel generalizing A F with
  | zero =>
    have eq := eq_of_subset_of_card_le s (by simpa using n)
    exact ⟨F,f,eq ▸ t⟩
  | succ k ih =>
    by_cases eq : A = U
    · exact ⟨F,f,eq ▸ t⟩
    obtain ⟨x,hx,y,hy,miss,g,hg,j⟩ := c A s ⟨r,t.root⟩ eq
    apply ih (t.extend hx miss j) (insert_subset hy s) (insert_subset hg f)
    rw [card_insert_of_not_mem miss]
    omega

theorem separation (l : Tree r A F) (h : Tree v B G) (d : Disjoint A B)
    (j : Joins e r v) : Disjoint F G ∧ e ∉ F ∪ G := by
  have no := disjoint_left.mp d
  constructor
  · exact disjoint_left.mpr fun _ m n => no (l.ends m).1 (h.ends n).1
  intro he
  rcases mem_union.mp he with m | m
  · rcases j with rfl | rfl
    · exact no (l.ends m).2 h.root
    · exact no (l.ends m).1 h.root
  · rcases j with rfl | rfl
    · exact no l.root (h.ends m).1
    · exact no l.root (h.ends m).2

theorem Tree.size (t : Tree r A F) : F.card + 1 = A.card := by
  induction t with
  | leaf => simp
  | join l h d j il ir =>
    obtain ⟨sep,fresh⟩ := separation l h d j
    rw [card_insert_of_not_mem fresh,card_union_of_disjoint sep,card_union_of_disjoint d]
    omega

theorem spanning (c : Connected U E) (hr : r ∈ U) (lim : E.card < U.card) :
    Tree r U E := by
  obtain ⟨H,s,t⟩ := grow c (.leaf r) (singleton_subset_iff.mpr hr)
    (empty_subset _) U.card (by omega)
  have eq := eq_of_subset_of_card_le s (by have := t.size; omega)
  exact eq ▸ t

def Touch (e : V × V) (x : V) := e.1 = x ∨ e.2 = x

def Cross (e : V × V) (B : Finset V) :=
  ∃ x ∈ B, ∃ y ∉ B, Joins e x y

def Interior (E : Edges V) (r : V) (A : Finset V) (F : Edges V) :=
  ∀ g ∈ E, ∀ x ∈ A, x ≠ r → Touch g x → g ∈ F

theorem inside {x : V} (t : Tree r A F) (m : e ∈ F) (i : Touch e x) : x ∈ A := by
  rcases i with eq | eq
  · exact eq ▸ (t.ends m).1
  · exact eq ▸ (t.ends m).2

omit [DecidableEq V] in
theorem incident {x : V} (j : Joins e r v) (i : Touch e x) : x = r ∨ x = v := by
  rcases j with rfl | rfl <;> simpa [Touch,eq_comm,or_comm] using i

theorem split (l : Tree r A F) (h : Tree v B G) (d : Disjoint A B)
    (j : Joins e r v) (out : Interior E r (A ∪ B) (insert e (F ∪ G))) :
    Interior E r A F ∧ Interior E v B G ∧ (∀ g ∈ E, Cross g B → g = e) := by
  have no := disjoint_left.mp d
  refine ⟨?_,?_,?_⟩
  · intro g mg x mx ne i
    rcases mem_insert.mp (out g mg x (mem_union_left _ mx) ne i) with rfl | m
    · exact False.elim (no mx ((incident j i).resolve_left ne ▸ h.root : x ∈ B))
    exact (mem_union.mp m).resolve_right fun k => no mx (inside h k i)
  · intro g mg x mx ne i
    have nr : x ≠ r := fun eq => no l.root (eq ▸ mx)
    rcases mem_insert.mp (out g mg x (mem_union_right _ mx) nr i) with rfl | m
    · exact False.elim (nr ((incident j i).resolve_right ne))
    exact (mem_union.mp m).resolve_left fun k => no (inside l k i) mx
  · rintro g mg ⟨x,mx,y,my,link⟩
    have ix : Touch g x := by rcases link with rfl | rfl <;> simp [Touch]
    have iy : Touch g y := by rcases link with rfl | rfl <;> simp [Touch]
    have nr : x ≠ r := fun eq => no l.root (eq ▸ mx)
    rcases mem_insert.mp (out g mg x (mem_union_right _ mx) nr ix) with eq | m
    · exact eq
    rcases mem_union.mp m with k | k
    · exact False.elim (no (inside l k ix) mx)
    · exact False.elim (my (inside h k iy))

/-- A potential may underestimate each attachment, but must cover every
    possible split and every selected edge able to carry the cut. -/
structure Bound (U : Finset V) (w cap : V × V → Nat)
    (need : Finset V → Nat) (p : Finset V → V → Nat) : Prop where
  leaf : ∀ r ∈ U, p {r} r = 0
  join : ∀ A B, A ∪ B ⊆ U → Disjoint A B → ∀ r ∈ A, ∀ v ∈ B, ∀ e,
    Joins e r v → need B ≤ cap e → p (A ∪ B) r ≤ p A r + (p B v + w e)

def Adequate (U : Finset V) (E : Edges V) (need : Finset V → Nat)
    (cap : V × V → Nat) :=
  ∀ B ⊆ U, B.Nonempty → B ≠ U → ∀ e ∈ E, Cross e B →
    (∀ g ∈ E, Cross g B → g = e) → need B ≤ cap e

variable {w cap : V × V → Nat} {need : Finset V → Nat} {p : Finset V → V → Nat}

theorem Tree.lower (t : Tree r A F) (bd : Bound U w cap need p)
    (ok : Adequate U E need cap) (s : A ⊆ U) (f : F ⊆ E) (out : Interior E r A F) :
    p A r ≤ ∑ e ∈ F, w e := by
  induction t with
  | leaf x => simp [bd.leaf x (s (mem_singleton_self _))]
  | @join x y S T H K g l h d j il ir =>
    obtain ⟨sep,fresh⟩ := separation l h d j
    obtain ⟨ol,orr,unique⟩ := split l h d j out
    obtain ⟨mg,sub⟩ := insert_subset_iff.mp f
    obtain ⟨sl,sr⟩ := union_subset_iff.mp s
    obtain ⟨fl,fr⟩ := union_subset_iff.mp sub
    have nx : x ∉ T := disjoint_left.mp d l.root
    have proper : T ≠ U := fun eq => nx (eq.symm ▸ sl l.root)
    have cross : Cross g T := ⟨y,h.root,x,nx,Or.symm j⟩
    have price := bd.join S T s d x l.root y h.root g j
      (ok T sr ⟨y,h.root⟩ proper g mg cross unique)
    rw [sum_insert fresh,sum_union sep]
    have := il sl fl ol
    have := ir sr fr orr
    omega

theorem lower (c : Connected U E) (hr : r ∈ U) (lim : E.card < U.card)
    (bd : Bound U w cap need p) (ok : Adequate U E need cap) :
    p U r ≤ ∑ e ∈ E, w e :=
  (spanning c hr lim).lower bd ok (Subset.refl _) (Subset.refl _) (fun _ m _ _ _ _ => m)

/-- The sum of installed capacities across each cut must cover its
    positive requirement. This premise still has to be derived from flows. -/
noncomputable def crossing (E : Edges V) (B : Finset V) : Edges V := by
  classical
  exact E.filter (fun e => Cross e B)

omit [DecidableEq V] in
theorem mem_crossing : e ∈ crossing E B ↔ e ∈ E ∧ Cross e B := by
  classical
  simp [crossing]

def Cuts (U : Finset V) (E : Edges V) (need : Finset V → Nat)
    (cap : V × V → Nat) :=
  ∀ B ⊆ U, B.Nonempty → B ≠ U →
    0 < need B ∧ need B ≤ ∑ e ∈ crossing E B, cap e

theorem Cuts.connected (cuts : Cuts U E need cap)
    (ends : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U) : Connected U E := by
  intro S s ne proper
  obtain ⟨pos,le⟩ := cuts S s ne proper
  have nonempty : (crossing E S).Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty,sum_empty] at le
    omega
  obtain ⟨g,m⟩ := nonempty
  obtain ⟨mg,x,mx,y,my,j⟩ := mem_crossing.mp m
  refine ⟨x,mx,y,?_,my,g,mg,j⟩
  rcases j with rfl | rfl
  · exact (ends _ mg).2
  · exact (ends _ mg).1

theorem Cuts.adequate (cuts : Cuts U E need cap) : Adequate U E need cap := by
  intro S s ne proper g mg cross unique
  have eq : crossing E S = {g} := by
    ext z
    rw [mem_crossing,mem_singleton]
    exact ⟨fun h => unique z h.1 h.2,fun h => h.symm ▸ And.intro mg cross⟩
  simpa [eq] using (cuts S s ne proper).2

/-- Either the aggregate opening bound already excludes a cheaper design
    or its selected edges form a tree to which the potential applies. -/
theorem designLower (hr : r ∈ U) (ends : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U)
    (cuts : Cuts U E need cap) (bd : Bound U w cap need p) (k deficit : Nat)
    (opening : k * E.card ≤ (∑ e ∈ E, w e) + deficit)
    (threshold : p U r + deficit ≤ k * U.card) : p U r ≤ ∑ e ∈ E, w e := by
  by_cases lim : E.card < U.card
  · exact lower (cuts.connected ends) hr lim bd cuts.adequate
  have := Nat.mul_le_mul_left k (Nat.le_of_not_lt lim)
  omega

#print axioms designLower
end ORProof.TreeCover
