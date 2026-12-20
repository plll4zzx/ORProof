import ORProof.TableProgram
import ORProof.SourceWitness

/- Independently checked surface derivations for a pure, canonical fragment.
   A source witness carries typed syntax only. Its spelling and its denotation
   are computed inside Lean, with no quoted Lean functions in the witness. -/
namespace ORProof.TableSource
open SourceWitness Indexed Knapsack TableProgram Structured

structure Names where
  alg : String
  stride : String
  table : String
  i : String
  c : String
  prior : String
  cell : String
  chosen : String
  j : String
  used : String
  k : String
  room : String
  binder : String

def valid (b : Names) : Bool :=
  let locals := [b.stride,b.table,b.i,b.c,b.prior,b.cell,b.chosen,b.j,b.used,b.k,b.room,b.binder]
  let reserved := ["w","v","capacity","n","x","true","false","or","and","result"]
  identifier b.alg && locals.all identifier && decide (locals ++ reserved).Nodup

structure Input where
  n : Nat
  W : Nat
  w : Vec
  v : Values

inductive N where | stride | i | c | prior | used
inductive Z where | cell | j | k | room

def N.name (b : Names) : N → String
  | .stride => b.stride | .i => b.i | .c => b.c | .prior => b.prior | .used => b.used
def Z.name (b : Names) : Z → String
  | .cell => b.cell | .j => b.j | .k => b.k | .room => b.room

def N.read (s : Frame) : N → Nat
  | .stride => s.stride | .i => s.i | .c => s.c | .prior => s.prior | .used => s.used
def Z.read (s : Frame) : Z → Int
  | .cell => s.cell | .j => s.j | .k => s.k | .room => s.room

def N.write (s : Frame) (x : Nat) : N → Frame
  | .stride => {s with stride := x} | .i => {s with i := x} | .c => {s with c := x}
  | .prior => {s with prior := x} | .used => {s with used := x}
def Z.write (s : Frame) (x : Int) : Z → Frame
  | .cell => {s with cell := x} | .j => {s with j := x}
  | .k => {s with k := x} | .room => {s with room := x}

inductive E : Type → Type 1 where
  | lit : Nat → E Nat
  | n : E Nat
  | cap : E Nat
  | h : E Nat
  | nat : N → E Nat
  | int : Z → E Int
  | cast : E Nat → E Int
  | add : E Nat → E Nat → E Nat
  | mul : E Nat → E Nat → E Nat
  | plus : E Int → E Int → E Int
  | times : E Int → E Int → E Int
  | sub : E Int → E Int → E Int
  | best : E Int → E Int → E Int
  | wt : E Nat → E Nat
  | wtI : E Int → E Nat
  | value : E Nat → E Int
  | bit : E Nat → E Nat
  | cell : E Nat → E Int
  | cellI : E Int → E Int
  | sum : E Nat → E Int → E Int
  | lt : E Nat → E Nat → E Prop
  | le : E Nat → E Nat → E Prop
  | ltI : E Int → E Int → E Prop
  | leI : E Int → E Int → E Prop
  | eqI : E Int → E Int → E Prop

def E.eval (d : Input) (s : Frame) (h : Nat) : {α : Type} → E α → α
  | _, .lit x => x
  | _, .n => d.n
  | _, .cap => d.W
  | _, .h => h
  | _, .nat x => x.read s
  | _, .int x => x.read s
  | _, .cast x => Int.ofNat (x.eval d s h)
  | _, .add x y => x.eval d s h + y.eval d s h
  | _, .mul x y => x.eval d s h * y.eval d s h
  | _, .plus x y => x.eval d s h + y.eval d s h
  | _, .times x y => x.eval d s h * y.eval d s h
  | _, .sub x y => x.eval d s h - y.eval d s h
  | _, .best x y => max (x.eval d s h) (y.eval d s h)
  | _, .wt x => d.w (x.eval d s h)
  | _, .wtI x => d.w (x.eval d s h).toNat
  | _, .value x => d.v (x.eval d s h)
  | _, .bit x => s.chosen (x.eval d s h)
  | _, .cell x => s.table (x.eval d s h)
  | _, .cellI x => s.table (x.eval d s h).toNat
  | _, .sum x y => sumI (x.eval d s h) (fun j => y.eval d s j)
  | _, .lt x y => x.eval d s h < y.eval d s h
  | _, .le x y => x.eval d s h ≤ y.eval d s h
  | _, .ltI x y => x.eval d s h < y.eval d s h
  | _, .leI x y => x.eval d s h ≤ y.eval d s h
  | _, .eqI x y => x.eval d s h = y.eval d s h

def all : List Prop → Prop
  | [] => True
  | [p] => p
  | p :: q :: ps => p ∧ all (q :: ps)

def E.checks (d : Input) (s : Frame) (h : Nat) : {α : Type} → E α → List Prop
  | _, .cast x => x.checks d s h
  | _, .add x y | _, .mul x y | _, .lt x y | _, .le x y =>
    x.checks d s h ++ y.checks d s h
  | _, .plus x y | _, .times x y | _, .sub x y | _, .best x y
  | _, .ltI x y | _, .leI x y | _, .eqI x y => x.checks d s h ++ y.checks d s h
  | _, .wt x | _, .value x => x.checks d s h ++ [x.eval d s h < d.n]
  | _, .wtI x => x.checks d s h ++ [0 ≤ x.eval d s h, (x.eval d s h).toNat < d.n]
  | _, .bit x => x.checks d s h ++ [x.eval d s h < s.chosenSize]
  | _, .cell x => x.checks d s h ++ [x.eval d s h < s.tableSize]
  | _, .cellI x => x.checks d s h ++ [0 ≤ x.eval d s h, (x.eval d s h).toNat < s.tableSize]
  | _, .sum x y => x.checks d s h ++ [∀ j, j < x.eval d s h → all (y.checks d s j)]
  | _, _ => []

def wrap (atPrec opPrec : Nat) (s : String) :=
  if opPrec < atPrec then "(" ++ s ++ ")" else s

def E.text (b : Names) (p : Nat) : {α : Type} → E α → String
  | _, .lit x => toString x
  | _, .n => "n"
  | _, .cap => "capacity"
  | _, .h => b.binder
  | _, .nat x => x.name b
  | _, .int x => x.name b
  | _, .cast x => x.text b p
  | _, .add x y | _, .plus x y => wrap p 2 (x.text b 2 ++ " + " ++ y.text b 3)
  | _, .mul x y | _, .times x y => wrap p 3 (x.text b 3 ++ " * " ++ y.text b 4)
  | _, .sub x y => wrap p 2 (x.text b 2 ++ " - " ++ y.text b 3)
  | _, .best x y => "max(" ++ x.text b 0 ++ ", " ++ y.text b 0 ++ ")"
  | _, .wt x | _, .wtI x => "w[" ++ x.text b 0 ++ "]"
  | _, .value x => "v[" ++ x.text b 0 ++ "]"
  | _, .bit x => b.chosen ++ "[" ++ x.text b 0 ++ "]"
  | _, .cell x | _, .cellI x => b.table ++ "[" ++ x.text b 0 ++ "]"
  | _, .sum x y => "sum(" ++ b.binder ++ ", " ++ x.text b 0 ++ ", " ++ y.text b 0 ++ ")"
  | _, .lt x y | _, .ltI x y => x.text b 2 ++ " < " ++ y.text b 2
  | _, .le x y | _, .leI x y => x.text b 2 ++ " <= " ++ y.text b 2
  | _, .eqI x y => x.text b 2 ++ " == " ++ y.text b 2

inductive Write where
  | nat : N → E Nat → Write
  | int : Z → E Int → Write
  | initTable : E Nat → E Int → Write
  | initChosen : E Nat → E Nat → Write
  | table : E Nat → E Int → Write
  | chosen : E Int → E Nat → Write

def Write.text (b : Names) : Write → String
  | .nat slot x => slot.name b ++ " = " ++ x.text b 0
  | .int slot x => slot.name b ++ " = " ++ x.text b 0
  | .initTable count x => b.table ++ " = fill(" ++ count.text b 0 ++ ", " ++ x.text b 0 ++ ")"
  | .initChosen count x => b.chosen ++ " = fill(" ++ count.text b 0 ++ ", " ++ x.text b 0 ++ ")"
  | .table i x => b.table ++ "[" ++ i.text b 0 ++ "] = " ++ x.text b 0
  | .chosen i x => b.chosen ++ "[" ++ i.text b 0 ++ "] = " ++ x.text b 0

def Write.checks (d : Input) (s : Frame) : Write → List Prop
  | .nat _ x | .int _ x => x.checks d s 0
  | .initTable count x | .initChosen count x => count.checks d s 0 ++ x.checks d s 0
  | .table i x => i.checks d s 0 ++ [i.eval d s 0 < s.tableSize] ++ x.checks d s 0
  | .chosen i x => i.checks d s 0 ++ [0 ≤ i.eval d s 0, (i.eval d s 0).toNat < s.chosenSize]
      ++ x.checks d s 0

/-- Multi-assignment reads the old frame even for the second destination. -/
def Write.apply (d : Input) (s t : Frame) : Write → Frame
  | .nat slot x => slot.write t (x.eval d s 0)
  | .int slot x => slot.write t (x.eval d s 0)
  | .initTable count x => {t with tableSize := count.eval d s 0, table := fun _ => x.eval d s 0}
  | .initChosen count x => {t with chosenSize := count.eval d s 0, chosen := fun _ => x.eval d s 0}
  | .table i x => {t with table := fun k => if k = i.eval d s 0 then x.eval d s 0 else s.table k}
  | .chosen i x => {t with chosen := fun k =>
      if k = (i.eval d s 0).toNat then x.eval d s 0 else s.chosen k}

inductive Cmd where
  | phase : String → Cmd
  | decl : Bool → Write → Cmd
  | update : List Write → Cmd
  | verify : E Prop → Cmd
  | ret : Cmd
  | test : E Prop → Cmd → Cmd
  | repeatWhile : E Prop → List (E Prop) → E Int → Cmd → Cmd
  | seq : Cmd → Cmd → Cmd

def Cmd.text (b : Names) (pad : String) : Cmd → List String
  | .phase name => [pad ++ "phase " ++ name]
  | .decl isState x => [pad ++ (if isState then "state " else "let ") ++ x.text b]
  | .update xs => [pad ++ "update " ++ String.intercalate ", " (xs.map (Write.text b))]
  | .verify p => [pad ++ "assert " ++ p.text b 0]
  | .ret => [pad ++ "return x = " ++ b.chosen]
  | .test p body => (pad ++ "if " ++ p.text b 0) :: body.text b (pad ++ "  ")
  | .repeatWhile p inv rank body =>
    (pad ++ "while " ++ p.text b 0 ++
      String.join (inv.map (fun q => " invariant " ++ q.text b 0)) ++
      " decreases " ++ rank.text b 0) :: body.text b (pad ++ "  ")
  | .seq a c => a.text b pad ++ c.text b pad

noncomputable def Cmd.run (d : Input) : Cmd → Code Frame
  | .phase _ => step (fun _ => True) id
  | .decl _ x => step (fun s => all (x.checks d s)) (fun s => x.apply d s s)
  | .update xs => step (fun s => all (xs.flatMap (Write.checks d s)))
      (fun s => xs.foldl (fun t x => x.apply d s t) s)
  | .verify p => step (fun s => all (p.checks d s 0 ++ [p.eval d s 0])) id
  | .ret => step (fun s => s.chosenSize = d.n) (fun s => {s with answer := s.chosen})
  | .test p body => branch (fun s => all (p.checks d s 0)) (fun s => p.eval d s 0) (body.run d) some
  | .repeatWhile p inv rank body => loop
      (fun s => all (p.checks d s 0 ++ inv.flatMap (fun q => q.checks d s 0 ++ [q.eval d s 0]) ++
        rank.checks d s 0)) (fun s => p.eval d s 0) (fun s => rank.eval d s 0) (body.run d)
  | .seq a b => Structured.seq (a.run d) (b.run d)

/-- This derivation has a single, explicit declaration for each slot, no
    shadowing, disjoint simultaneous writes and exactly one terminal return.
    Only this closed syntax is admitted by the table theorem below. -/
def tableBody : Cmd :=
  let i := E.nat .i
  let c := E.nat .c
  let stride := E.nat .stride
  let idx := E.nat .prior
  let cell := E.int .cell
  let j := E.int .j
  let k := E.int .k
  let room := E.int .room
  let used := E.nat .used
  let one := E.lit 1
  let zero := E.lit 0
  let width := E.add .cap one
  let addr := fun row => E.plus (.times row (.cast stride)) room
  let fill := Cmd.seq (.decl false (.nat .prior (.add (.mul i stride) c))) <|
    .seq (.decl true (.int .cell (.cell idx))) <|
    .seq (.test (.le (.wt i) c)
        (.update [.int .cell (.best cell (.plus (.cellI (.sub (.cast idx) (.cast (.wt i)))) (.value i)))])) <|
    .update [.table (.add idx stride) cell, .nat .c (.add c one)]
  let row := Cmd.seq (.decl true (.nat .c zero)) <|
    .seq (.repeatWhile (.le c .cap) [.le c stride] (.sub (.cast stride) (.cast c)) fill) <|
    .update [.nat .i (.add i one)]
  let recover := Cmd.seq (.decl false (.int .k (.sub j (.cast one)))) <|
    .seq (.decl false (.int .room (.sub (.cast .cap) (.cast used)))) <|
    .seq (.test (.ltI (.cellI (addr k)) (.cellI (addr j)))
        (.update [.chosen k one, .nat .used (.add used (.wtI k))])) <|
    .update [.int .j k]
  .seq (.phase "preprocess") <|
  .seq (.decl false (.nat .stride width)) <|
  .seq (.decl true (.initTable (.mul (.add .n one) width) (.sub (.cast zero) (.cast zero)))) <|
  .seq (.decl true (.nat .i zero)) <|
  .seq (.phase "compute") <|
  .seq (.repeatWhile (.lt i .n) [.le i .n] (.sub (.cast .n) (.cast i)) row) <|
  .seq (.phase "postprocess") <|
  .seq (.decl true (.initChosen .n zero)) <|
  .seq (.decl true (.int .j (.sub (.cast .n) (.cast zero)))) <|
  .seq (.decl true (.nat .used zero)) <|
  .seq (.repeatWhile (.ltI (.cast zero) j) [.leI (.cast zero) j, .leI j (.cast .n), .le used .cap]
    j recover) <|
  .seq (.phase "verify") <|
  .seq (.verify (.le used .cap)) <|
  .seq (.verify (.eqI (.sum .n (.times (.cast (.bit .h)) (.value .h)))
    (.cell (.add (.mul .n stride) .cap)))) .ret

def spelling (b : Names) (body : Cmd) : List String :=
  "program v1" :: ("algorithm " ++ b.alg ++ "() implements host") :: body.text b "  "

noncomputable def grammar :
    Grammar Names Cmd (Nat → Nat → Vec → Values → Code Frame) where
  library := [tableBody]
  valid := valid
  spell := spelling
  meaning := fun body n W w v => body.run ⟨n,W,w,v⟩

abbrev Reads (source : String) (b : Names) := grammar.Reads source b tableBody
noncomputable abbrev interpret := grammar.decode

set_option maxHeartbeats 2000000 in
theorem corresponds : grammar.meaning tableBody = TableProgram.program := by rfl

theorem recognized {source : String} {b : Names} (ok : Reads source b) :
    interpret source b = some TableProgram.program := by
  exact (grammar.singleton source b rfl ok).trans (congrArg some corresponds)

theorem rejected {source : String} {b : Names} (bad : ¬ Reads source b) :
    interpret source b = none := by
  apply grammar.missing
  intro t mem
  have eq : t = tableBody := List.mem_singleton.mp mem
  subst t
  exact bad

end ORProof.TableSource
