import ORProof.Enclosure

/- The shape of the frontier is independent of the objective. -/
namespace ORProof.Queue.Policy
open Enclosure

def Well (b : Box) := ∀ p ∈ b, p.1 ≤ p.2

def Sub (b seed : Box) := ∀ xs, contains b xs = true → contains seed xs = true

def Good (m : Model) (seed : Box) (r : Region) :=
  Well r.box ∧ Sub r.box seed ∧ r = m.annotate r.box

def Root (m : Model) (seed : Box) (xs : List Int) :=
  contains seed xs = true ∧ accepts xs m.constraints = true

variable {b seed : Box} {r : Region} {m : Model} {i : Nat} {lo hi : Int}

theorem free_iff : i ∈ free b ↔ ∃ a d, b[i]? = some (a,d) ∧ a ≠ d := by
  constructor
  · intro h
    obtain ⟨⟨⟨a,d⟩,k⟩,mem,eq⟩ := List.mem_filterMap.mp h
    have get : b[k]? = some (a,d) := List.mem_zipIdx_iff_getElem?.mp mem
    simp at eq
    exact ⟨a,d,eq.2 ▸ get,eq.1⟩
  · rintro ⟨a,d,h,ne⟩
    exact List.mem_filterMap.mpr ⟨((a,d),i), List.mem_zipIdx_iff_getElem?.mpr h, by simp [ne]⟩

theorem axisValid (w : Well b) (mem : i ∈ free b) :
    ∃ a d, b[i]? = some (a,d) ∧ a < d := by
  obtain ⟨a,d,get,ne⟩ := free_iff.mp mem
  have le : a ≤ d := w _ (List.mem_of_getElem? get)
  exact ⟨a,d,get,by omega⟩

private def factor (p : Int × Int) := if p.1 = p.2 then 1 else (p.2-p.1+2).toNat

private theorem weight_fold (b : Box) (n : Nat) :
    b.foldl (fun k p => if p.1 == p.2 then k else k * (p.2-p.1+2).toNat) n =
      n * b.foldr (fun p a => factor p * a) 1 := by
  induction b generalizing n with
  | nil => simp
  | cons p t ih =>
    rw [List.foldl_cons,ih]
    by_cases h : p.1 = p.2 <;> simp [factor,h,Nat.mul_assoc]

theorem weight_cons (p : Int × Int) (b : Box) : weight (p :: b) = factor p * weight b := by
  simp only [weight,weight_fold,Nat.one_mul,List.foldr_cons]

theorem positive (w : Well b) : 0 < weight b := by
  induction b with
  | nil => exact Nat.zero_lt_one
  | cons p t ih =>
    have le := w p (by simp)
    rw [weight_cons]
    exact Nat.mul_pos (by unfold factor; split <;> omega)
      (ih fun z hz => w z (List.mem_cons_of_mem _ hz))

theorem splitWeight (get : b[i]? = some (lo,hi)) (lt : lo < hi) (v : Int) :
    weight b = ((hi-lo+1).toNat + 1) * weight (b.set i (v,v)) := by
  induction b generalizing i with
  | nil => simp at get
  | cons p t ih =>
    cases i with
    | zero =>
      simp at get
      subst p
      simp [weight_cons,factor,Int.ne_of_lt lt,show (hi-lo+2).toNat = (hi-lo+1).toNat + 1 by omega]
    | succ i =>
      rw [List.set_cons_succ,weight_cons,weight_cons,ih (i:=i) (by simpa using get)]
      exact Nat.mul_left_comm _ _ _

theorem splitWell (w : Well b) (i : Nat) (v : Int) : Well (b.set i (v,v)) := by
  induction b generalizing i with
  | nil => simp [Well]
  | cons p t ih =>
    have first := w p (by simp)
    have tail : Well t := fun z hz => w z (List.mem_cons_of_mem _ hz)
    cases i with
    | zero => simpa [Well] using tail
    | succ i => simpa [Well,first] using ih tail i

private theorem cons_iff {p : Int × Int} {x : Int} {xs : List Int} :
    contains (p::b) (x::xs) = true ↔ (p.1 ≤ x ∧ x ≤ p.2) ∧ contains b xs = true := by
  simp [contains,and_left_comm,and_assoc,and_comm]

theorem splitSub (get : b[i]? = some (lo,hi)) {v : Int} (mem : v ∈ Frontier.valuesIn lo hi) :
    Sub (b.set i (v,v)) b := by
  have vs := (Frontier.exactRange _ _ _).mp mem
  induction b generalizing i with
  | nil => simp at get
  | cons p t ih =>
    intro xs h
    cases xs with
    | nil => simp [contains] at h
    | cons x xs =>
      cases i with
      | zero =>
        simp at get
        subst p
        obtain ⟨hx,ht⟩ := (cons_iff (b:=t) (p:=(v,v)) (x:=x) (xs:=xs)).mp h
        exact cons_iff.mpr ⟨by simp at hx ⊢; omega,ht⟩
      | succ i =>
        rw [List.set_cons_succ,cons_iff] at h
        exact cons_iff.mpr ⟨h.1,ih (i:=i) (by simpa using get) xs h.2⟩

theorem removeRank {q : List Region} (get : q[i]? = some r) :
    rank q = rank (q.eraseIdx i) + weight r.box := by
  induction q generalizing i with
  | nil => simp at get
  | cons a t ih =>
    cases i with
    | zero =>
      simp at get
      subst r
      simp [rank,Nat.add_comm]
    | succ i =>
      change weight a.box + rank t = _
      rw [List.eraseIdx_cons_succ, ih (i:=i) (by simpa using get)]
      exact (Nat.add_assoc _ _ _).symm

theorem appendRank (q rs : List Region) : rank (q ++ rs) = rank q + rank rs := by
  induction q with
  | nil => simp [rank]
  | cons a t ih =>
    change weight a.box + rank (t ++ rs) = (weight a.box + rank t) + rank rs
    rw [ih,Nat.add_assoc]

def children (m : Model) (b : Box) (i : Nat) (lo hi : Int) :=
  (Frontier.valuesIn lo hi).map fun v => m.annotate (b.set i (v,v))

theorem childBoxes (m : Model) (b : Box) (i : Nat) (lo hi : Int) :
    (children m b i lo hi).map Region.box =
      (Frontier.valuesIn lo hi).map (fun v => b.set i (v,v)) := by
  simp [children, Function.comp_def, Model.annotate]

theorem childGood (good : Good m seed r) (get : r.box[i]? = some (lo,hi)) :
    ∀ z ∈ children m r.box i lo hi, Good m seed z := by
  intro z hz
  obtain ⟨v,mem,rfl⟩ := List.mem_map.mp hz
  exact ⟨splitWell good.1 i v,fun xs h => good.2.1 xs (splitSub get mem xs h),rfl⟩

theorem childRank (m : Model) (w : Well b) (get : b[i]? = some (lo,hi)) (lt : lo < hi) :
    rank (children m b i lo hi) < weight b := by
  let k := weight (b.set i (lo,lo))
  have pos : 0 < k := positive (splitWell w i lo)
  have size : weight b = ((hi-lo+1).toNat + 1)*k := splitWeight get lt lo
  have same (v : Int) : weight (b.set i (v,v)) = k :=
    Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) ((splitWeight get lt v).symm.trans size)
  have sum (vs : List Int) :
      rank (vs.map fun v => m.annotate (b.set i (v,v))) = vs.length * k := by
    induction vs with
    | nil => simp [rank]
    | cons v tail ih =>
      change weight (b.set i (v,v)) + rank (tail.map fun v => m.annotate (b.set i (v,v))) = _
      rw [same, ih, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [children,sum,size]
  simp [Frontier.valuesIn,Nat.add_mul,pos]

theorem rankPositive {q : List Region} (good : ∀ z ∈ q, Good m seed z) (live : q ≠ []) :
    0 < rank q := by
  cases q with
  | nil => contradiction
  | cons a t =>
    have pos := positive (good a (by simp)).1
    change 0 < weight a.box + rank t
    omega

private def pointBox (xs : List Int) : Box := xs.map fun x => (x,x)

private theorem fixed (h : free b = []) : b = pointBox (b.map Prod.fst) := by
  have all : ∀ (j : Nat) (a d : Int), b[j]? = some (a,d) → a = d := by
    intro j a d get
    by_cases ne : a = d
    · exact ne
    have mem := (free_iff (i:=j)).mpr ⟨a,d,get,ne⟩
    simp [h] at mem
  unfold pointBox
  rw [List.map_map]
  conv => lhs; rw [← List.map_id b]
  apply List.map_congr_left
  rintro ⟨a,d⟩ mem
  obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp mem
  rw [all j a d get]
  rfl

private theorem exactRange (xs : List Int) (a : Term) :
    Enclosure.range (pointBox xs) a = (eval xs a,eval xs a) := by
  induction a with
  | coord i =>
    simp only [Enclosure.range,pointBox,List.getElem?_map,eval]
    cases xs[i]? <;> rfl
  | _ => simp [Enclosure.range,eval,product, *]

private theorem exactTest (xs : List Int) (a : Test) :
    possible (pointBox xs) a = accepts xs a := by
  induction a with
  | eq l d =>
    simp only [possible,accepts,exactRange]
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  | _ => simp [possible,accepts,exactRange, *]

private theorem member (xs : List Int) : contains (pointBox xs) xs = true := by
  induction xs with
  | nil => rfl
  | cons x t ih => exact cons_iff.mpr ⟨⟨Int.le_refl _,Int.le_refl _⟩,ih⟩

theorem annotated (h : Good m seed r) :
    Annotated m.value (Root m seed) id r := by
  obtain ⟨w,inside,eq⟩ := h
  constructor
  · intro x hx mem
    have good := Model.sound (m := m) (b := r.box) (xs := x) hx.2 mem
    rw [eq]
    exact good
  · intro leaf ok
    let xs := r.box.map Prod.fst
    have singleton : r.box = pointBox xs := fixed leaf
    have own : contains r.box xs = true := by rw [singleton]; exact member xs
    have exact := eq.trans (congrArg m.annotate singleton)
    refine ⟨xs,⟨inside xs own,?_⟩,rfl,?_⟩
    · rw [exact] at ok
      simpa [Model.annotate,exactTest] using ok
    · rw [exact]
      simp [Model.annotate,Model.value,exactRange]

end ORProof.Queue.Policy
