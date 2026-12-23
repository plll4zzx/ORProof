import ORProof.Gap
import ORProof.Bellman
import ORProof.Benders

namespace Transfer
open ORProof Semantics
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000

-- The experiment inserts only inert data from the frozen tasks and research runs.
-- INPUTS

theorem roles :
    b05.variables.map Variable.name = ["openA","openB","shippedA"] ∧
    b06.variables.map Variable.name = ["north","south","west","allSites"] ∧
    b07.variables.map Variable.name = ["soloB","soloA","both","late"] ∧
    b08.variables.map Variable.name = ["earlyM","earlyN","afterM","afterN"] ∧
    b09.variables.map Variable.name = ["earlyLow","lowOrder","highOrder","earlyHigh"] ∧
    [b05,b06,b07,b08,b09].all (fun t => t.unit == "USD" && t.guarantee == "feasible") = true :=
  by decide +kernel

abbrev Entry := Point × Int
abbrev Plans := List Entry

def image (t : Task) : Plans :=
  ((box t.variables).filter (safe t)).map fun p => (p, cost t p)

def same (xs ys : Plans) := xs.all (ys.contains ·) && ys.all (xs.contains ·)

theorem exactImage {t : Task} {xs : Plans} (v : valid t = true)
    (h : same xs (image t) = true) (p : Point) (z : Int) :
    (p,z) ∈ xs ↔ Possible t p ∧ cost t p = z := by
  simp only [same, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  have both : (p,z) ∈ xs ↔ (p,z) ∈ image t := ⟨h.1 _, h.2 _⟩
  rw [both]
  simp [image, Possible, problem, v, coverage, and_assoc]
  constructor
  · rintro ⟨a, ha, hs, rfl, hz⟩
    exact ⟨ha, hs, hz⟩
  · exact fun h => ⟨p, h.1, h.2.1, rfl, h.2.2⟩

-- A certificate covers the whole master partition. Empty blocks are allowed.
def best : Plans → Option Entry
  | [] => none
  | x::xs => match best xs with
    | none => some x
    | some y => if x.2 ≤ y.2 then some x else some y

def master (blocks : List Plans) := best (blocks.filterMap best)

theorem localBound {xs : Plans} {e : Entry} (mem : e ∈ xs) :
    ∃ p, best xs = some p ∧ p.2 ≤ e.2 := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with h|h
    · subst e
      cases hb : best xs with
      | none => exact ⟨x, by simp [best,hb], Int.le_refl _⟩
      | some y =>
        by_cases le : x.2 ≤ y.2
        · exact ⟨x,by simp [best,hb,le],Int.le_refl _⟩
        · exact ⟨y,by simp [best,hb,le],by omega⟩
    · obtain ⟨y,hb,hy⟩ := ih h
      by_cases le : x.2 ≤ y.2
      · exact ⟨x,by simp [best,hb,le],Int.le_trans le hy⟩
      · exact ⟨y,by simp [best,hb,le],hy⟩

theorem masterBound {blocks : List Plans} {winner e : Entry}
    (done : master blocks = some winner) (mem : e ∈ blocks.flatten) : winner.2 ≤ e.2 := by
  obtain ⟨block, hb, he⟩ := List.mem_flatten.mp mem
  obtain ⟨p, hp, lo⟩ := localBound he
  have included : p ∈ blocks.filterMap best := List.mem_filterMap.mpr ⟨block, hb, hp⟩
  obtain ⟨q, hq, hi⟩ := localBound included
  have eq : winner = q := Option.some.inj (done.symm.trans hq)
  rw [eq]
  exact Int.le_trans hi lo

structure Recovery (t : Task) (blocks : List Plans) (answer : Entry) : Prop where
  correspondence : ∀ p z, (p,z) ∈ blocks.flatten ↔ Possible t p ∧ cost t p = z
  recovered : master blocks = some answer
  optimal : Gap.Ratio t answer.1 1 1

theorem liftMaster {t : Task} {blocks : List Plans} {answer : Entry}
    (validTask : valid t = true) (direction : t.direction = "minimize")
    (mapping : same blocks.flatten (image t) = true)
    (recovery : master blocks = some answer)
    (hit : answer ∈ blocks.flatten) (nn : 0 ≤ answer.2)
    : Recovery t blocks answer := by
  have link := exactImage validTask mapping
  obtain ⟨feas, eq⟩ := (link answer.1 answer.2).mp hit
  refine ⟨link, recovery, direction, by decide, by decide, feas, ?_⟩
  intro y hy
  have bound : answer.2 ≤ cost t y :=
    masterBound recovery ((link y (cost t y)).mpr ⟨⟨validTask, hy⟩, rfl⟩)
  rw [eq]
  omega

def bits : List Int := [0,1]
def masks : Nat → List Point
  | 0 => [[]]
  | n+1 => bits.flatMap fun x => (masks n).map (x :: ·)

namespace Facility
open Benders

def network : Model := ⟨1, [("A",2),("B",2)], [("A",5),("B",2)],
  [⟨"shop",2,[("A",1),("B",3)]⟩]⟩

def shipment (a b q : Int) : Plan :=
  ⟨[("A",a == 1),("B",b == 1)], [⟨"shop","feasible",[("A",q),("B",2-q)]⟩]⟩

def blocks := bits.flatMap fun a => bits.map fun b =>
  ([0,1,2] : List Int).filterMap fun q =>
    let p := shipment a b q
    if network.recovered p then some ([a,b,q], network.total p.y p.x) else none

def winner := shipment 1 0 2
def cut : Cut := ⟨[("shop",3)], [("A",2),("B",0)], some winner⟩
def tree : Cover := .split (.split .shortage (.price 0)) (.price 0)

theorem globalCost : ∀ y x, network.feasible y x = true → 7 ≤ network.total y x := by
  have h := Model.optimum (m := network) (cs := [cut]) (tree := tree)
    (p := winner) (v := (7,1)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact h.2.2.2.2

theorem facility : Recovery b05 blocks answer05 :=
  liftMaster (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem fixedOpening :
    network.feasible winner.y winner.x = true ∧
    ∀ f, network.feasible winner.y f = true →
      network.total winner.y winner.x ≤ network.total winner.y f :=
  Model.recourse (c := cut) (by decide +kernel) rfl

theorem localNotGlobal : network.recovered (shipment 0 1 0) = true ∧
    network.total (shipment 0 1 0).y (shipment 0 1 0).x = 8 ∧
    network.recovered winner = true ∧ network.total winner.y winner.x < 8 ∧
    network.recovered (shipment 0 0 2) = false ∧
    network.closed [cut] 8 [] network.sites tree = false ∧
    network.recovered ⟨winner.opened,[]⟩ = false := by decide +kernel
end Facility

-- The same master can partition by facility opening, first route or set inclusion.
structure Column where
  clients : List Nat
  fee : Int
  legal : Bool
  deriving DecidableEq

def select (cols : List Column) (mask : Point) :=
  (cols.zip mask).filterMap fun (c,x) => if x == 1 then some c else none

def visits (route : List Column) (i : Nat) :=
  (route.filter (fun c => c.clients.contains i)).length

def accepts (clients : List Nat) (exactly : Bool) (cs : List Column) :=
  cs.all Column.legal && clients.all fun i =>
    if exactly then visits cs i == 1 else 0 < visits cs i

def splitColumns (cols : List Column) (clients : List Nat) (exactly : Bool) :=
  bits.map fun h => (masks (cols.length-1)).filterMap fun rest =>
    let xs := select cols (h::rest)
    if accepts clients exactly xs then some (h::rest,(xs.map Column.fee).sum) else none

def price (π : Nat → Int) (c : Column) := (c.clients.map π).sum

def improving (cols : List Column) (π : Nat → Int) (scale : Int) :=
  cols.filter fun c => c.legal && decide (scale * c.fee < price π c)

-- A column omitted from the pricing pool cannot be used in this theorem.
theorem allocate {pool xs : List Column} {π : Nat → Int} {k : Int}
    (closed : improving pool π k = []) (admitted : ∀ c ∈ xs, c ∈ pool ∧ c.legal = true) :
    (xs.map (price π)).sum ≤ k * (xs.map Column.fee).sum := by
  induction xs with
  | nil => simp
  | cons c xs ih =>
    have ok := admitted c (by simp)
    have hc : price π c ≤ k * c.fee := by
      apply Classical.byContradiction
      intro h
      have mem : c ∈ improving pool π k :=
        List.mem_filter.mpr ⟨ok.1, by simp [ok.2, show k * c.fee < price π c by omega]⟩
      simp [closed] at mem
    have tail := ih (fun d hd => admitted d (by simp [hd]))
    simp only [List.map_cons,List.sum_cons,Int.mul_add]
    omega

-- Translate coverage counts to a dual bound on every admitted mask.
def priced (pool : List Column) (clients : List Nat) (once : Bool)
    (π : Nat → Int) (floor : Int) :=
  (masks pool.length).all fun mask =>
    let xs := select pool mask
    !accepts clients once xs ||
      ((xs.all fun c => pool.contains c && c.legal) && decide (floor ≤ (xs.map (price π)).sum))

theorem priceBound {pool : List Column} {clients : List Nat} {once : Bool}
    {π : Nat → Int} {floor k : Int} (allPaid : priced pool clients once π floor = true)
    (closed : improving pool π k = []) {p : Point} (mem : p ∈ masks pool.length)
    (ok : accepts clients once (select pool p) = true) :
    floor ≤ k * ((select pool p).map Column.fee).sum := by
  have h := List.all_eq_true.mp allPaid p mem
  simp only [ok, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.contains_iff_mem] at h
  exact Int.le_trans h.2 (allocate closed h.1)

namespace Routing
-- Directed depot arcs (travel time, fee). Service is instantaneous.
def arc : Nat → Nat → Nat × Int
  | 0,1 => (1,3)
  | 0,2 => (1,1)
  | 1,2 => (1,0)
  | 2,1 => (3,0)
  | 1,0 => (1,1)
  | 2,0 => (1,4)
  | _,_ => (0,0)

def drive : Nat → Nat → List Nat → Bool × Int
  | fromNode, _, [] => (true,(arc fromNode 0).2)
  | fromNode, t, i :: rest =>
    let leg := arc fromNode i
    let arrival := t + leg.1
    let later := drive i arrival rest
    (decide (arrival ≤ if i = 1 then 2 else 3) && later.1, leg.2 + later.2)

def column (path : List Nat) : Column :=
  let r := drive 0 0 path
  ⟨path,r.2,r.1⟩

def customers : List Nat := [1,2]
def paths := customers.reverse.map (fun i => [i]) ++ customers.flatMap fun i =>
  (customers.erase i).map (fun j => [i,j])
def pool := paths.map column
def initial (i : Nat) : Int := if i = 1 then 4 else 5
def finalPrice (i : Nat) : Int := if i = 1 then 3 else 4

theorem complete (xs : List Nat) (members : ∀ i ∈ xs, i ∈ customers)
    (distinct : xs.Nodup) (nonempty : xs ≠ []) : xs ∈ paths := by
  match xs with
  | [] => contradiction
  | [i] =>
    have h := members i (by simp)
    simp [customers] at h
    rcases h with rfl|rfl <;> decide
  | i::j::rest =>
    have hi := members i (by simp)
    have hj := members j (by simp)
    simp [customers] at hi hj
    cases rest with
    | nil =>
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> first | decide | simp at distinct
    | cons k tail =>
      have hk := members k (by simp)
      simp [customers] at hk
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;>
        simp at distinct

def start := pool.take 2
def expanded := start ++ improving pool initial 1
def blocks := splitColumns pool customers true

theorem pricing :
    improving start initial 1 = [] ∧ improving pool initial 1 = [column [1,2]] ∧
    (master (splitColumns start customers true)).map Prod.snd = some 9 ∧
    (master (splitColumns expanded customers true)).map Prod.snd = some 7 ∧
    improving pool finalPrice 1 = [] ∧
    (column [2,1]).fee < (column [1,2]).fee ∧ (column [2,1]).legal = false ∧
    accepts customers true [column [1]] = false := by decide +kernel

theorem noMissedColumn (xs : List Nat) (members : ∀ i ∈ xs, i ∈ customers)
    (distinct : xs.Nodup) (nonempty : xs ≠ []) (ok : (column xs).legal = true) :
    price finalPrice (column xs) ≤ (column xs).fee := by
  have included : column xs ∈ pool := List.mem_map.mpr ⟨xs, complete xs members distinct nonempty, rfl⟩
  have closed : improving pool finalPrice 1 = [] := pricing.2.2.2.2.1
  have h := allocate (xs := [column xs]) closed (by simpa using And.intro included ok)
  simpa using h

-- Joining the two singletons in opposite orders changes the time-window test.
def joins (routes : List Column) : List (List Column) :=
  match routes with
  | [a,b] => [[column (a.clients ++ b.clients)], [column (b.clients ++ a.clients)]]
  | _ => []

theorem neighborhood :
    (joins start).filter (accepts customers true) = [[column [1,2]]] ∧
    (column [1,2]).fee < (start.map Column.fee).sum ∧
    (master (splitColumns expanded customers true)).map (fun e => (e.1 ++ [0],e.2)) =
      some answer07 := by decide +kernel

theorem bound (mask : Point) (h : mask ∈ masks pool.length)
    (ok : accepts customers true (select pool mask) = true) :
    7 ≤ ((select pool mask).map Column.fee).sum := by
  have step := priceBound (π := finalPrice) (floor := 7) (k := 1)
    (by decide +kernel) (by decide +kernel) h ok
  omega

theorem routing : Recovery b07 blocks answer07 :=
  liftMaster (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Routing

namespace Cover
def pool : List Column :=
  [⟨[1,2],2,true⟩, ⟨[2,3],3,true⟩, ⟨[1,3],2,true⟩, ⟨[1,2,3],10,true⟩]
def blocks := splitColumns pool [1,2,3] false
def dual (i : Nat) : Int := if i = 1 then 1 else 3

theorem rounded (mask : Point) (h : mask ∈ masks pool.length)
    (ok : accepts [1,2,3] false (select pool mask) = true) :
    4 ≤ ((select pool mask).map Column.fee).sum := by
  have step := priceBound (π := dual) (floor := 7) (k := 2)
    (by decide +kernel) (by decide +kernel) h ok
  omega

theorem cover : Recovery b06 blocks answer06 :=
  liftMaster (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem factor (mask : Point) (h : mask ∈ masks pool.length)
    (ok : accepts [1,2,3] false (select pool mask) = true) :
    7 * answer06.2 ≤ 8 * ((select pool mask).map Column.fee).sum := by
  have dualFloor := priceBound (π := dual) (floor := 7) (k := 2)
    (by decide +kernel) (by decide +kernel) h ok
  have upper : answer06.2 = 4 := by decide +kernel
  omega

theorem noDouble : ¬ Gap.Ratio b06 [0,0,0,1] 2 1 := by
  intro h
  have bad := (h.2.2.2.2 _ cover.optimal.2.2.2.1.2).2
  exact (by decide +kernel : ¬ (1:Int) * cost b06 [0,0,0,1] ≤ 2 * cost b06 answer06.1) bad
end Cover

namespace Shop
structure Slot where
  machine : String
  start : Nat
  duration : Nat
  fee : Int
  deriving DecidableEq

def first : List Slot := [⟨"M",0,1,2⟩, ⟨"N",1,1,4⟩]
def second : List Slot := [⟨"M",1,1,1⟩, ⟨"N",2,1,5⟩]
def busy : Slot := ⟨"M",0,1,0⟩

def apart (a b : Slot) :=
  a.machine != b.machine || decide (a.start + a.duration ≤ b.start || b.start + b.duration ≤ a.start)
def tick (a : Slot) := (List.range a.duration).map (fun i => (a.machine,a.start+i))
def interval (a b : Slot) :=
  decide (a.start + a.duration ≤ b.start) && apart a b && apart busy a && apart busy b
def calendar (a b : Slot) :=
  decide (a.start + a.duration ≤ b.start) && decide (tick a ++ tick b ++ tick busy).Nodup

def encode (a b : Slot) :=
  (first.map (fun x => if a == x then (1:Int) else 0)) ++
  (second.map (fun x => if b == x then (1:Int) else 0))
def schedule (test : Slot → Slot → Bool) :=
  first.map fun a => second.filterMap fun b =>
    if test a b then some (encode a b, a.fee+b.fee) else none

theorem representations :
    (first.all fun a => second.all fun b => interval a b == calendar a b) = true ∧
    (master (schedule (fun a b => decide (a.start + a.duration ≤ b.start)))).map Prod.snd = some 3 ∧
    safe b08 [1,0,1,0] = false ∧ safe b08 [0,1,1,0] = false := by decide +kernel

theorem shop : Recovery b08 (schedule calendar) answer08 :=
  liftMaster (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Shop

namespace DP
open Bellman

-- Solve from the terminal layer, then check the entire table, including off-path states.
def choose (m : Model) (edges : Stage) (next : Bellman.Row) (s : String) : Int × String :=
  let candidates := edges.filterMap fun e =>
    if e.src == s then some (e.gain + value next e.dst, e.action) else none
  match candidates with
  | [] => (0,"")
  | x::xs => xs.foldl (fun a b => if m.beats a.1 b.1 then a else b) x

def solve (m : Model) : List Stage → List Bellman.Row
  | [] => [m.terminal]
  | es::rest =>
    let rs := solve m rest
    (m.states.map fun s => (s,choose m es (rs.headD []) s)) :: rs

def path (m : Model) := recover m.stages (solve m m.stages) m.initial
def score (m : Model) := value ((solve m m.stages).headD []) m.initial

theorem solved (m : Model) (start : m.initial ∈ m.states)
    (ok : m.check m.stages (solve m m.stages) = true) :
    m.Optimal m.stages m.initial (path m) (score m) := by
  unfold path score
  cases h : solve m m.stages with
  | nil =>
    rw [h] at ok
    cases hl : m.stages <;> simp [hl, Model.check] at ok
  | cons r rs => exact m.sound (r := r) (rs := rs) (by rw [← h]; exact ok) start

def zero (ss : List String) : Bellman.Row := ss.map fun s => (s,0,"")

def pack (capacity : Nat) (items : List (Nat × Int)) : Model :=
  let states := List.range (capacity+1)
  let stages := items.map fun (w,v) => states.flatMap fun r =>
    [Edge.mk (toString r) "skip" (toString r) 0] ++
    if w ≤ r then [Edge.mk (toString r) "take" (toString (r-w)) v] else []
  ⟨states.map toString,toString capacity,false,1,stages,zero (states.map toString)⟩

def sack := pack capacity items

theorem knapsack :
    sack.Optimal sack.stages sack.initial (path sack) (score sack) ∧ score sack = 15 ∧
    (path sack).map Edge.action = ["take","take","skip","take","skip"] :=
  ⟨solved sack (by decide +kernel) (by decide +kernel), by decide +kernel, by decide +kernel⟩

-- One common action precedes observation. Each later action is a contingent
-- pair: each component can depend only on its own demand and entering stock.
def response (stock : Int) : List (Int × Int) :=
  bits.flatMap fun l => ([0,1,2] : List Int).filterMap fun h =>
    if stock+l-1 = 0 ∧ 0 ≤ stock+h-2 then some (l,h) else none

theorem responseIff (s l h : Int) :
    (l,h) ∈ response s ↔
    0 ≤ l ∧ l ≤ 1 ∧ 0 ≤ h ∧ h ≤ 2 ∧ s+l = 1 ∧ 2 ≤ s+h := by
  simp [response, bits, List.mem_filterMap]
  omega

def expense (l h : Int) := 2*l + 4*h
def code (l h : Int) := toString l ++ "/" ++ toString h
def continuations (s : Int) : Stage :=
  (response s).map fun (l,h) => ⟨toString s,code l h,"0",expense l h⟩

-- Equal stock after any two histories gives the same continuation set,
-- immediate costs and successor state. Accrued costs do not enter the key.
theorem sufficient (a b c d : Int) (sameStock : a+b = c+d) :
    continuations (a+b) = continuations (c+d) ∧
    ∀ l h : Int, (a+b+l-1 = 0 ∧ 0 ≤ a+b+h-2) ↔
                 (c+d+l-1 = 0 ∧ 0 ≤ c+d+h-2) := by rw [sameStock]; simp

def inventory : Model :=
  let first := bits.flatMap fun s => bits.map fun a =>
    Edge.mk (toString s) (toString a) (toString a) (3*a)
  ⟨["0","1"],"0",true,1,[first,bits.flatMap continuations],zero ["0","1"]⟩

def policies := bits.map fun s => (response s).map fun (l,h) =>
  ([s,l,h,s],3*s + expense l h)

def decode : List Edge → Option Entry
  | [a,b] => do
    let s ← bits.find? fun i => toString i == a.action
    let (l,h) ← (response s).find? fun (l,h) => code l h == b.action
    return ([s,l,h,s],a.gain+b.gain)
  | _ => none

theorem balance : Recovery b09 policies answer09 :=
  liftMaster (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem stock :
    inventory.Optimal inventory.stages inventory.initial (path inventory) (score inventory) ∧
    decode (path inventory) = some answer09 ∧ score inventory = answer09.2 ∧
    inventory.check inventory.stages (solve sack sack.stages) = false ∧
    safe b09 [0,1,1,1] = false ∧ response 0 ≠ response 1 :=
  ⟨solved inventory (by decide +kernel) (by decide +kernel), by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem continuationOptimal (s : String) (hs : s ∈ inventory.states) :
    ∃ r rs, (solve inventory inventory.stages).drop 1 = r :: rs ∧
      inventory.Optimal (inventory.stages.drop 1) s
        (recover (inventory.stages.drop 1) (List.drop 1 (solve inventory inventory.stages)) s)
        (value r s) := by
  obtain ⟨r, rs, eq, all⟩ := inventory.suffixOptimal
    (layers := inventory.stages) (rows := solve inventory inventory.stages)
    (by decide +kernel) 1 (by decide +kernel)
  exact ⟨r,rs,eq,all s hs⟩

-- Every feasible original decision induces a real path, even if it was
-- never visited while following the optimal policy.
theorem realized (p : Point) (feasible : Possible b09 p) :
    ∃ path, Run inventory.terminal inventory.stages inventory.initial path (cost b09 p) ∧
      decode path = some (p,cost b09 p) := by
  have mem := (balance.correspondence p (cost b09 p)).mpr ⟨feasible,rfl⟩
  obtain ⟨block,hb,he⟩ := List.mem_flatten.mp mem
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hb
  obtain ⟨⟨l,h⟩,hr,eq⟩ := List.mem_map.mp he
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,charge⟩ := eq
  let a : Edge := ⟨"0",toString s,toString s,3*s⟩
  let b : Edge := ⟨toString s,code l h,"0",expense l h⟩
  refine ⟨[a,b],?_,?_⟩
  · rw [← charge]
    have first : a ∈ inventory.stages.headD [] :=
      List.mem_flatMap.mpr ⟨(0:Int),by decide, List.mem_map.mpr ⟨s,hs,rfl⟩⟩
    have second : b ∈ bits.flatMap continuations :=
      List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨(l,h),hr,rfl⟩⟩
    have run := Run.step (terminal := inventory.terminal) first
      (Run.step second (Run.stop (terminal := inventory.terminal) b.dst))
    change Run _ _ _ _ (3*s + (expense l h + 0)) at run
    rw [Int.add_zero] at run
    exact run
  · simp [bits] at hs
    rcases hs with rfl|rfl
    · have unique : l = 1 ∧ h = 2 := by have := (responseIff _ _ _).mp hr; omega
      obtain ⟨rfl,rfl⟩ := unique
      decide +kernel
    · have opts : l = 0 ∧ (h = 1 ∨ h = 2) := by have := (responseIff _ _ _).mp hr; omega
      obtain ⟨rfl,rfl|rfl⟩ := opts <;> decide +kernel

end DP
end Transfer
