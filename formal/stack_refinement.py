"""Derive full-input stack proofs by stepping the independently decoded typed blocks."""
import json
from textwrap import indent

from core.math import Vector
from core.revision import require
from core.wire import REPORT
from formal.expected import literal
from formal.stack_machine import array, slot


def sub(code):
    return indent(code,"  ").lstrip()


def branch(code):
    return "· "+sub(code)


def conditions(tag,truths,target):
    """Rewrite propositions as propositions, including tests between two integers.
    Using a positive equality as a substitution could rewrite unrelated registers.
    """
    if not truths:
        return ""
    tests = [tag+str(i) for i in range(len(truths))]
    rewrites = ", ".join(("↓eq_true " if ok else "↓eq_false ")+name
                         for name,ok in zip(tests,truths))
    simplify = "simp (config := {failIfUnchanged := false}) only"
    logic = ("or_true,true_or,false_or,or_false, ↓reduceIte,not_true_eq_false,"
             "not_false_eq_true,false_implies,true_implies,and_true,true_and")
    return (f"{simplify} [true_and,and_true,eq_self] at {' '.join(tests)} {target}\n"
            f"{simplify} [{rewrites}] at {target}\n"
            f"{simplify} [{logic}] at {target}\n")


class Refinement:
    """Proof search supplies intermediate frames only. Lean executes each actual instruction."""
    def __init__(self, g, render, step):
        self.step = step
        self.g = g
        self.read = render
        self.keys = [k for k,_,_ in g.proc.layout]
        self.extra = [k for k in self.keys if k not in (*g.regs,g.out,g.cursor)]
        self.n = g.params[g.length]
        self.size = f"[({slot(g.out)},{g.n})]"
        self.rank = f"[({g.head},{self.n} - ↑i)]"
        self.visits = 0

    def frame(self,pc,env,out,loops="[]",temps=None):
        g = self.g
        cells = []
        for key in self.keys:
            if key == g.out and out:
                cells.append("some ("+out+")")
            elif key in env:
                cells.append("some ["+env[key]+"]")
            elif key in self.extra and temps:
                cells.append(f"{temps} {slot(key)}")
            else:
                cells.append("none")
        return f"⟨0,{pc},{array(cells)},0,none,{self.size if out else '[]'},{loops}⟩"

    def move(self, frames, *, head=False, tests=()):
        proof = """intro c account ha
simp [edges,ORProof.StackPaths.view,stateAt,machine,step,perform,cell,value,evalTerm,
  put,back,readCell,requireSome,StateT.bind,StateT.pure,bind,pure,
  guard,charge,visible,Option.mapM,prepare,commit,validate,ORProof.StackPaths.menu,binary,bit,List.range_succ,
  List.getElem?_eq_getElem ha, *,List.replicate_succ,-List.getD_eq_getElem?_getD,-List.getElem?_eq_getElem,List.getElem?_cons_zero,List.getElem?_cons_succ]
all_goals try simp (disch := omega) [if_pos,if_neg,StateT.bind,StateT.pure,bind,pure,charge,visible,ha,List.getElem?_eq_getElem ha,-List.getD_eq_getElem?_getD]
all_goals omega"""
        tests = list(dict.fromkeys(tests))
        if tests:
            # Split short-circuit tests before evaluating the instrumented branch.
            # Only potentially consistent cases reach the instruction proof.
            split = [f"all_goals by_cases atom{i} : {t} <;> try omega" for i,t in enumerate(tests)]
            atoms = " ".join(f"atom{i}" for i in range(len(tests)))
            clean = f"try simp [-List.getD_eq_getElem?_getD] at {atoms}"
            proof = "\n".join(split)+"\nall_goals (\n"+indent(clean+"\n"+proof,"  ")+"\n)"
        if head:
            proof = "rcases hpast with rfl|rfl <;> (\n"+indent(proof,"  ")+"\n)"
        if type(frames) is str:
            return f"refine one (x := {frames}) ?_ ?_\n"+branch(proof)+"\n"
        return f"refine move (xs := {array(frames)}) ?_ ?_\n"+branch(proof)+"\n"

    def setup(self):
        g = self.g
        env,out,steps = {},None,[]
        for b in g.blocks[:g.head]:
            key = b.args[0]
            if key == g.out:
                out = f"List.replicate {g.n} {g.initial}"
            else:
                env[key] = g.seed[key]
            steps.append(self.move(".inr "+self.frame(b.next,env,out)))
        initial = self.frame(0,{},None)
        return f"""by
  intro p hp
  have startLoop := atHead p hp {g.n} 0 (model p).seed [] [] (fun _ => none)
    (by simp [model]) rfl (Or.inl rfl) (prefixLaws p hp).start
  simp [validInput] at hp
  refine beginAt (model p) {initial} {{calls := [1]}} rfl (by decide) ?_
  {sub("".join(steps))}\n  simpa [model] using startLoop"""

    def finish(self):
        g = self.g
        steps = []
        for b in g.blocks[g.blocks[g.head].alternate:-1]:
            steps.append(self.move(".inr "+self.frame(b.next,g.env,"pre",temps="extra")))
        steps.append(self.move(".inl [pre]"))
        return "".join(steps)+"exact At.done _ _"

    def body(self, pc, env, val):
        self.visits += 1
        require(self.visits<=1024,"E_BUDGET","/refinement","bounded symbolic paths",self.visits)
        g = self.g
        if pc == g.head:
            extras = "extra"
            for k in self.extra:
                if k in env:
                    extras = f"(fun j => if j = {slot(k)} then some [{env[k]}] else {extras} j)"
            return f"""have nextInv : (model p).inv (i+1) {g.registers(env)} := by
  simp [model,-List.getD_eq_getElem?_getD] at valid ⊢ <;> omega
have next := ih (i+1) {g.registers(env)} (pre ++ [{val}]) {self.rank} {extras}
  (by omega) (by simp [len]) (Or.inr (by simp; omega)) nextInv
simpa [List.set_append_right _ _ (Nat.le_of_eq len),List.replicate_succ,len] using next"""
        b = g.blocks[pc]
        a = b.args
        def read(t,frame=env):
            return self.read(t,frame,at=g.cursor)
        def to(j,state=env,value=val):
            out = f"pre ++ {value} :: List.replicate k {g.initial}"
            return ".inr "+self.frame(j,state,out,self.rank,"extra")
        if b.op in ("if","choose"):
            return self.split(b,env,val,read,to)
        state,value = env.copy(),val
        if b.op == "update":
            for key,_,t in a:
                if key == g.out:
                    value = read(t)
                else:
                    state[key] = read(t)
        elif b.op in ("state","let"):
            state[a[0]] = read(a[1])
        elif b.op == "assert":
            cond = read(a[0])
            return (f"have passed : {cond} := by omega\n"+
                    "simp only [↓eq_true passed, ↓reduceIte] at valid ⊢\n"+
                    self.move(to(b.next))+self.body(b.next,state,value))
        return self.move(to(b.next,state,value))+self.body(b.next,state,value)

    def split(self,b,env,val,read,to):
        def atoms(t,state):
            if t.op in ("and","or"):
                for arg in t.args:
                    yield from atoms(arg,state)
            else:
                yield read(t,state)

        if b.op=="if":
            cond = read(b.args[0])
            tag = f"branch{self.visits}_"
            return f"by_cases {tag}0 : {cond}\n"+"\n".join(
                branch(conditions(tag,[ok],"valid ⊢")+self.move(to(j),tests=atoms(b.args[0],env))+
                       self.body(j,env,val)) for ok,j in ((True,b.next),(False,b.alternate)))
        key,size,guard,score,fallback = b.args
        tag = f"test{self.visits}_"
        opts = [{**env,key:f"({i} : Int)"} for i in range(size.value)]

        facts = [test for opt in opts for test in atoms(guard,opt)]

        def viable(proof):
            return "first | omega | (\n"+indent(proof,"  ")+"\n)"

        def cases(done):
            j = len(done)
            if j<len(opts):
                return (f"by_cases {tag}{j} : {read(guard,opts[j])}\n"+
                        branch(viable(cases(done+[True])))+"\n"+branch(viable(cases(done+[False]))))
            children = [(b.next,opt) for opt,ok in zip(opts,done) if ok]
            if not children and fallback:
                children = [(b.alternate,env)]
            reduce = conditions(tag,done,"valid ⊢" if children else "valid")
            if not children:
                return "exfalso\n"+reduce+"omega"

            def build(items):
                (pc,state),*rest = items
                child = self.body(pc,state,val)
                if not rest:
                    return child
                return "refine fork ?_ ?_\n"+branch(child)+"\n"+(
                    "apply single\n" if len(rest)==1 else "")+build(rest)
            frames = [to(pc,state) for pc,state in children]
            prices = [read(score,state) for pc,state in children if pc==b.next]
            order = [f"({price} < {prev})" for i,price in enumerate(prices) for prev in prices[:i]]
            step = self.move(frames[0] if len(frames)==1 else frames,tests=facts+order)
            return reduce+step+build(children)
        return cases([])

    def induction(self,unpack,hints):
        g = self.g
        pc = g.blocks[g.head]
        head = self.frame(g.head,g.env,f"pre ++ List.replicate left {g.initial}","prev","extra")
        past = f"prev = [] ∨ prev = [({g.head},{self.n} - ↑i + 1)]"
        leave = self.move(".inr "+self.frame(pc.alternate,g.env,"pre",temps="extra"),head=True)
        enter = self.move(".inr "+self.frame(pc.next,g.env,
            f"pre ++ {g.initial} :: List.replicate k {g.initial}",self.rank,"extra"),head=True)
        reads = []
        for j,v in enumerate(g.problem.params):
            if isinstance(v.kind,Vector):
                reads.append(f"    have get{j} : p.i{j}[i]? = some (p.i{j}.getD i 0) := by simp [List.getD,show i < p.i{j}.length by omega]")
        body = self.body(pc.next,g.env,g.initial)
        signature = f"""∀ p, validInput p → ∀ (left i : Nat) (s : Regs) (pre : Cell)
    (prev : List (Nat × Int)) (extra : Nat → Option Cell),
    i+left = {g.n} → pre.length = i → ({past}) → (model p).inv i s →
    At (machine p) (.inr {head}) (site (model p) i s (pre ++ List.replicate left {g.initial}))"""
        proof = f"""by
  intro p hp left
  have laws := prefixLaws p hp
  unfold validInput at hp
  {unpack}
  induction left with
  | zero =>
    intro i s pre prev extra size len hpast hs
    have pos : i = (model p).n := by simp [model] at *; omega
    have exit := (laws.close s (pos ▸ hs)).1
    rw [pos, leave _ _ _ exit]
    simp only [List.replicate_zero,List.append_nil]
    simp [model] at hs exit
    {indent(leave+self.finish(),"    ").lstrip()}
  | succ k ih =>
    intro i s pre prev extra size len hpast hs
    have small : i < {g.n} := by omega
{chr(10).join(reads)}
    have hi : i < {g.n} := small
{chr(10).join(hints)}
    have valid := laws.preserve i s small hs
    rw [unroll (model p) small]
    simp only [model,Round.safe,Model.localPost,decide_eq_true_eq] at valid
    simp only [model] at hs
    have expand : (model p).step i s = {self.step} := rfl
    simp only [expand,follow,decide_eq_true_eq]
    {indent(enter+body,"    ").lstrip()}"""
        return signature,proof

    def emit(self,define,theorem,depend,unpack,hints):
        g = self.g
        ir = dict(parameters=list(g.params),procedures=[g.proc.key()])
        keys = literal(REPORT.encode(ir,"/keys").decode())
        # Decode only the procedure structure here. Every input cell is replaced
        # by its quantified value, and each concrete decode must agree by rfl.
        seed = literal(json.dumps({k:0 for k in g.params}))
        cells = array(g.params[v.name] if isinstance(v.kind,Vector) else f"[{g.params[v.name]}]"
                      for v in g.problem.params)
        define("machine","Inputs → Program",
               f"fun p => {{ (readStackMachine {keys} {seed}) with inputs := {cells} }}")
        depend("StackRefinement","move","unroll","beginAt","transfer")
        theorem("atHead",*self.induction(unpack,hints))
        theorem("stackFamily","∀ p, validInput p → Aligned (machine p) (model p)",self.setup())
        clause = ""
        result = "exact ⟨y,answer,decisionBound p hp y _ run⟩"
        if g.optimize:
            order = "≥" if g.problem.direction=="maximize" else "≤"
            clause = (f" ∧ ∀ z, (model p).feasible z → sum (model p).score y {g.n} "
                      f"{order} sum (model p).score z {g.n}")
        if g.comparison:
            clause = (f" ∧ ∀ z, (model p).feasible z → quality "
                      f"(sum (model p).score y {g.n}) (sum (model p).score z {g.n})")
            result = ("obtain ⟨ok,cost⟩ := decisionBound p hp y _ run\n"
                      "  exact ⟨y,answer,ok,cost,globalComparison p hp y _ run⟩")
        theorem("stackGuarantee",f"""∀ p, validInput p → ∀ s, start (machine p) = some s →
    ∀ r, ORProof.StackPaths.Walk (machine p) true s r →
      ∃ y, r.answer = [y] ∧ (model p).feasible y ∧
        r.events.length ≤ {g.head+1+g.finish} + {g.n} * {g.longest+1}{clause}""",
                f"""by
  intro p hp s init r walk
  obtain ⟨y,answer,run⟩ := transfer (model p) (stackFamily p hp) init walk
  {result}""")
