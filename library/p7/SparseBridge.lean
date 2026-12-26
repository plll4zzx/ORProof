/- Link the packed relaxation to the rows of the sparse MPS decoder.
   Sparse coordinates start at 1. Bit positions start at 0. -/
namespace ORProof.Packed
open ORProof.SparseBytes
open ORProof.SparseDual (Row dot)

def liftPoint (y : Point) (n i : Nat) : Int := if i < n then y (i+1) else 0

theorem clear (x : Point) (p i n : Nat) (hi : i < n) (hp : p.testBit i = true) :
    mass x p n = mass x (p ^^^ 2^i) n + x i := by
  have e (j : Nat) (hj : j ≤ i) : mass x p j = mass x (p ^^^ 2^i) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp [mass,ih (by omega),Nat.testBit_xor,Nat.testBit_two_pow,show i ≠ j by omega,
        show j ≠ i by omega]
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i = n
    · subst n
      simp [mass,e i (by omega),Nat.testBit_xor,Nat.testBit_two_pow,hp]
    · simp only [mass,Nat.testBit_xor,Nat.testBit_two_pow,h,show n ≠ i by omega]
      simp
      have := ih (by omega)
      omega

def covers (n : Nat) : Row → Nat → Nat → Bool
  | [],p,q => p == 0 && q == 0
  | (j,a)::xs,p,q =>
    if a == 0 then covers n xs p q else
    decide (0 < j ∧ j ≤ n) &&
    (if a == 1 then p.testBit (j-1) && covers n xs (p ^^^ 2^(j-1)) q
     else a == -1 && q.testBit (j-1) && covers n xs p (q ^^^ 2^(j-1)))

theorem covered (y : Point) (n : Nat) (r : Row) (p q : Nat) (ok : covers n r p q) :
    dot y r = mass (liftPoint y n) p n - mass (liftPoint y n) q n := by
  induction r generalizing p q with
  | nil => simp [covers] at ok; simp [dot,ok.1,ok.2]
  | cons a xs ih =>
    rcases a with ⟨j,a⟩
    rw [covers] at ok
    split at ok
    · simp_all [dot,ih _ _ ok]
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hj,hjn⟩,ok⟩ := ok
    have v : liftPoint y n (j-1) = y j := by simp [liftPoint,show j-1 < n by omega,show j-1+1=j by omega]
    split at ok <;> simp only [Bool.and_eq_true] at ok
    · have := clear (liftPoint y n) p (j-1) n (by omega) ok.1
      rw [v] at this
      simp_all only [beq_iff_eq,dot,Int.one_mul,ih _ _ ok.2]
      omega
    · have := clear (liftPoint y n) q (j-1) n (by omega) ok.1.2
      rw [v] at this
      simp only [beq_iff_eq] at ok
      simp [dot,ok.1.1,ih _ _ ok.2]
      omega

def source (rs : Array Row) (n i : Nat) (b : Int) (p q : Nat) : Bool :=
  match rs[i]? with
  | some ((0,a)::t) => a == b && covers n t p q
  | _ => false

theorem source_ok (m : Model) (y : Point) (hy : Feasible m y)
    {n i : Nat} {b : Int} {p q : Nat} (ok : source m.rows.toArray n i b p q) :
    b + mass (liftPoint y n) p n ≤ mass (liftPoint y n) q n := by
  simp only [source,List.getElem?_toArray] at ok
  split at ok <;> try contradiction
  rename_i a t he
  simp at ok
  have v := hy.2 _ (List.mem_of_getElem? he)
  rw [dot,hy.1,Int.mul_one,covered _ _ _ _ _ ok.2,ok.1] at v
  omega

def matchesRow (rs : Array Row) (n : Nat) : Term → List Nat → Bool
  | .row _ r p q,[i] => source rs n i r p q
  | .cut _ a b c _,[i,j,k] =>
    source rs n i (-1) a 0 && source rs n j (-1) b 0 && source rs n k (-1) c 0
  | .fee ..,[] => true
  | _,_ => false

theorem matches_ok (m : Model) (y : Point) (hy : Feasible m y)
    {n : Nat} {t : Term} {ids : List Nat} (ok : matchesRow m.rows.toArray n t ids) :
    t.assume (liftPoint y n) n := by
  unfold matchesRow at ok
  split at ok
  · exact source_ok m y hy ok
  · simp only [Bool.and_eq_true] at ok
    have a := source_ok m y hy ok.1.1
    have b := source_ok m y hy ok.1.2
    have c := source_ok m y hy ok.2
    simp only [zero,Term.assume] at *
    omega
  · trivial
  · contradiction

def sources (rs : Array Row) (n : Nat) : List Term → List (List Nat) → Bool
  | [],[] => true
  | t::ts,ids::rest => matchesRow rs n t ids && sources rs n ts rest
  | _,_ => false

theorem sources_ok (m : Model) (y : Point) (hy : Feasible m y)
    {n : Nat} {ts : List Term} {ids : List (List Nat)} (ok : sources m.rows.toArray n ts ids) :
    Sat (liftPoint y n) n ts := by
  induction ts generalizing ids with
  | nil => simp [Sat]
  | cons t ts ih =>
    cases ids with
    | nil => contradiction
    | cons a ids =>
      simp only [sources,Bool.and_eq_true] at ok
      intro u hu
      rcases List.mem_cons.mp hu with rfl|h
      · exact matches_ok m y hy ok.1
      · exact ih ok.2 u h

def domain (rs : Array Row) (base i : Nat) : Bool :=
  match rs[base+2*i]? with
  | some [(0,b),(j,a)] => decide (0 ≤ b) && j == i+1 && a == -1
  | _ => false

theorem domain_ok (m : Model) (y : Point) (hy : Feasible m y)
    {n base : Nat} (ok : (List.range n).all (domain m.rows.toArray base)) :
    ∀ i, 0 ≤ liftPoint y n i := by
  intro i
  unfold liftPoint
  split
  · rename_i h
    have u := List.all_eq_true.mp ok i (List.mem_range.mpr h)
    simp only [domain,List.getElem?_toArray] at u
    split at u <;> try contradiction
    rename_i b j a he
    have v := hy.2 _ (List.mem_of_getElem? he)
    simp at u
    simp [dot,hy.1,u.1.2,u.2] at v
    omega
  · exact Int.le_refl _

def fees (ts : List Term) := ts.filter fun t => match t with
  | .fee .. => true
  | _ => false

theorem charges (x : Point) (n : Nat) (ts : List Term) :
    cost x n (fees ts) = cost x n ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [cost,fees,Term.price] at * <;> exact ih

def rate (i : Nat) : Term → Int
  | .fee w p q => (w : Int)*((if p.testBit i then 1 else 0) - (if q.testBit i then 1 else 0))
  | _ => 0

def coeff (ts : List Term) (i : Nat) := (ts.map (rate i)).sum

theorem priceStep (x : Point) (n : Nat) (ts : List Term) :
    cost x (n+1) ts = coeff ts n * x n + cost x n ts := by
  have step (t : Term) : t.price x (n+1) = rate n t * x n + t.price x n := by
    cases t with
    | fee w p q =>
      cases hp : p.testBit n <;> cases hq : q.testBit n <;>
        simp [Term.price,rate,mass,hp,hq,Int.mul_sub,Int.mul_add,Int.neg_mul] <;> omega
    | _ => simp [Term.price,rate]
  induction ts with
  | nil => simp [cost,coeff]
  | cons t ts ih =>
    simp only [cost,coeff,List.map_cons,List.sum_cons,Int.add_mul] at *
    rw [step,ih]
    omega

def priceMatch (ts : List Term) : Nat → Row → Bool
  | 0,r => r.isEmpty
  | n+1,r =>
    if r.head?.map Prod.fst == some (n+1) then
      r.head?.map Prod.snd == some (coeff ts n) && priceMatch ts n r.tail
    else coeff ts n == 0 && priceMatch ts n r

theorem price_ok (y : Point) (n : Nat) (ts : List Term) (r : Row)
    (ok : priceMatch ts n r) (N : Nat) (le : n ≤ N) :
    dot y r = cost (liftPoint y N) n ts := by
  induction n generalizing r with
  | zero =>
    simp [priceMatch] at ok
    subst r
    induction ts with
    | nil => rfl
    | cons t ts ih => cases t <;> simp [cost,Term.price,mass] at * <;> exact ih
  | succ n ih =>
    rw [priceStep]
    rw [priceMatch] at ok
    split at ok
    · rename_i h
      cases r with
      | nil => simp at h
      | cons a r =>
        rcases a with ⟨j,v⟩
        simp at h ok
        rw [dot,h,ok.1,ih _ ok.2 (by omega)]
        simp [liftPoint,show n < N by omega]
    · simp at ok
      simp [ih _ ok.2 (by omega),ok.1]

def linked (m : Model) (n base : Nat) (ts : List Term) (ids : List (List Nat)) (off : Int) : Bool :=
  let rs := m.rows.toArray
  m.names.length == n && (List.range n).all (domain rs base) &&
    sources rs n ts ids && m.objective.head? == some (0,off) &&
    priceMatch (fees ts) n m.objective.tail

theorem transfer (m : Model) (n base : Nat) (ts : List Term)
    (ids : List (List Nat)) (off z : Int) (ok : linked m n base ts ids off)
    (bound : ∀ x, (∀ i, 0 ≤ x i) → Sat x n ts → z ≤ cost x n ts + off) :
    ∀ y, Feasible m y → z ≤ dot y m.objective := by
  intro y hy
  simp only [linked,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨_,hd⟩,hs⟩,head⟩,price⟩ := ok
  have h := bound _ (domain_ok m y hy hd) (sources_ok m y hy hs)
  have e := price_ok y _ _ _ price n (Nat.le_refl _)
  rw [charges] at e
  cases hr : m.objective with
  | nil => simp [hr] at head
  | cons a r =>
    simp [hr] at head e
    rw [head,dot,hy.1,Int.mul_one,e]
    omega

end ORProof.Packed
