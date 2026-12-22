"""Generate local prefix obligations from typed single-pass vector programs."""
from core.math import Vector
from core.revision import require
from core.wire import REPORT
from formal.stack_refinement import Refinement
from formal.prefix_comparison import Comparison
from formal.expected import Expectations, literal
from formal.family_cost import alternatives
from formal.loops import _and, _require
from formal.stack_machine import array


def global_ref(t, key):
    return t.op == "global" and t.value == key


def integer(x):
    return f"({x} : Int)"


def expr(t, env, *, at=None, decision=None):
    """The only permitted index is the current cursor or the sum binder."""
    _require(t.kind in ("Int","Nat","Bool"), t.path, "integer or test", t.kind)
    if t.op == "literal":
        if type(t.value) is bool:
            return "True" if t.value else "False"
        return integer(t.value)
    if t.op == "global":
        _require(t.value in env,t.path,"bound scalar",t.value)
        return env[t.value]
    if t.op == "at":
        v,j = t.args
        valid = (j.op == "local" and j.value == 0 if decision is not None
                 else at is not None and global_ref(j,at))
        _require(valid and v.op == "global" and (v.value == decision or v.value in env),
                 t.path,"input at current index",v.value)
        return "x" if v.value == decision else f"({env[v.value]}.getD i 0)"
    symbols = {"+":"+","-":"-","*":"*","==":"=","<":"<","<=":"≤","and":"∧","or":"∨"}
    _require(t.op in symbols,t.path,"total integer arithmetic",t.op)
    a,b = (expr(y,env,at=at,decision=decision) for y in t.args)
    out = f"({a} {symbols[t.op]} {b})"
    require(len(out) <= 8192,"E_BUDGET",t.path,"bounded expression",len(out))
    return out


def test(cond, yes, no="Round.stuck"):
    return f"(Round.test (decide ({cond})) {yes} {no})"


class Generator:
    def __init__(self, program, task, *, comparison=None):
        c, m = task.contract, task.computation
        _require(c.scope=="family" and c.actions=="all" and c.steps is None and c.stop=="solution"
                 and len(c.guarantees)==1 and task.guarantee.kind in ("feasible","optimal","ratio","additive"),
                 "/contract","all-action solution family",c.id)
        _require(task.trust=="lean" and task.algorithm_class.membership=="total" and m.stream is None
                 and not m.oracles and all(o.when=="start" for o in m.observations)
                 and all(v is None for _,v in m.limits),"/analysis","offline total without limits",m.id)
        p = self.problem = c.problem
        self.optimize = task.guarantee.kind == "optimal" and comparison is None
        _require(program.problem==p.id and len(p.decisions)==1 and isinstance(p.decisions[0].kind,Vector)
                 and p.decisions[0].kind.element in ("Int","Nat"),"/problem","integer vector",p.id)
        self.decision = d = p.decisions[0]
        self.length = d.kind.size
        self.params = {v.name:f"p.i{j}" for j,v in enumerate(p.params)}
        _require(any(v.name==self.length and v.kind=="Nat" for v in p.params)
                 and all(v.kind in ("Nat","Int",Vector(self.length,"Nat"),Vector(self.length,"Int"))
                         for v in p.params),"/params","common length and integer elements",p.id)
        self.n = self.params[self.length]+".toNat"
        _require(len(program.procedures)==1,"/procedures","one traversal",len(program.procedures))
        self.proc, = program.procedures
        self.blocks = bs = self.proc.blocks
        heads = [j for j,b in enumerate(bs) if b.op=="while"]
        _require(len(heads)==1 and self.proc.entry==0,"/body","one loop",heads)
        self.head, = heads
        loop = bs[self.head]
        guard, self.invariants, rank = loop.args
        _require(guard.op=="<" and guard.args[0].op=="global" and global_ref(guard.args[1],self.length)
                 and rank.op=="-" and rank.args==guard.args[::-1],loop.path,"forward cursor and remaining length",guard.op)
        self.cursor = guard.args[0].value
        self.seed = self.params.copy()
        self.regs, self.out = {}, None
        for j,b in enumerate(bs[:self.head]):
            _require(b.op in ("state","let") and b.next==j+1,b.path,"straight-line initialization",b.op)
            k,t,size = b.args
            value = expr(t,self.seed)
            if size is not None:
                _require(global_ref(size,self.length) and self.out is None,b.path,"one decision vector",k)
                self.out,self.initial = k,value
            elif k == self.cursor:
                _require(t.op=="literal" and t.value==0,b.path,"cursor initially zero",value)
                self.seed[k] = value
            else:
                self.regs[k] = "s.v"+str(len(self.regs))
                self.seed[k] = value
        _require(self.out and self.cursor in self.seed and self.cursor.startswith("@"),
                 loop.path,"initialized output and cursor",self.cursor)
        self.env = {**self.params, **self.regs, self.cursor:"(↑i : Int)"}
        tail = bs[loop.alternate:]
        _require(tail and all(b.op=="assert" and b.next==loop.alternate+j+1 for j,b in enumerate(tail[:-1]))
                 and tail[-1].op=="return" and global_ref(tail[-1].args[0][1],self.out),
                 "/return","checks and return of decision vector","unsupported")
        self.exit = _and([expr(b.args[0],self.env) for b in tail[:-1]])
        self.finish = len(tail)
        self.resources = []
        for t in p.constraints:
            _require(t.op=="<=",t.path,"upper bound on sum",t.op)
            total,limit = t.args
            slots = {v.args[0].value for v in self.invariants if v.op=="<=" and v.args[1]==limit
                     and v.args[0].op=="global" and v.args[0].value in self.regs}
            _require(len(slots)==1,t.path,"one accumulator invariant for this limit",sorted(slots))
            self.resources.append((self.column(total),expr(limit,self.params),self.regs[slots.pop()]))
        self.score = self.column(p.objective)
        lo,hi = d.domain
        self.comparison = None
        if comparison is not None or task.guarantee.kind in ("ratio","additive"):
            self.comparison = Comparison(self,task.guarantee,comparison,expr)
        require(not (self.optimize or self.comparison) or hi-lo <= 15,"E_BUDGET","/domain","at most 16 comparison values",hi-lo+1)

    def column(self, t):
        _require(t.op=="sum" and global_ref(t.args[0],self.length),t.path,"same-length sum",t.op)
        return expr(t.args[1],self.params,decision=self.decision.name)

    def registers(self, env):
        return "(Regs.mk"+"".join(" "+env[k] for k in self.regs)+")"

    def walk(self, pc, env, output, advanced=False, ticks=0):
        self.visits += 1
        require(self.visits<=512 and ticks<=96,"E_BUDGET","/body","bounded loop body",self.visits)
        if pc==self.head:
            _require(advanced,"/cursor","one increment on each back edge","missing")
            self.longest = max(self.longest,ticks)
            return f"(Round.done {self.registers(env)} {output})"
        _require(self.head < pc < self.blocks[self.head].alternate,"/body","loop region",pc)
        b = self.blocks[pc]
        a = b.args
        at = None if advanced else self.cursor

        def read(t,state=env):
            return expr(t,state,at=at)

        def go(index=b.next,state=env,value=output,moved=advanced):
            return self.walk(index,state,value,moved,ticks+1)

        if b.op=="update":
            # Simultaneous writes read the same pre-state, including the old cursor.
            state, value, moved = env.copy(),output,advanced
            for k,j,t in a:
                if k==self.out:
                    _require(at and j and global_ref(j,at),b.path,"write current cell",k)
                    value = read(t)
                elif k==self.cursor:
                    _require(at and t.op=="+" and global_ref(t.args[0],at) and
                             t.args[1].op=="literal" and t.args[1].value==1,b.path,"unit advance",k)
                    state[k],moved = read(t),True
                else:
                    _require(j is None,b.path,"scalar register",k)
                    state[k] = read(t)
            code = go(state=state,value=value,moved=moved)
        elif b.op in ("let","state"):
            _require(a[2] is None,b.path,"scalar temporary",a[0])
            code = go(state={**env,a[0]:read(a[1])})
        elif b.op in ("if","assert"):
            code = test(read(a[0]),go(),go(b.alternate) if b.op=="if" else "Round.stuck")
        else:
            _require(b.op=="choose" and a[0]!=self.cursor,b.path,"finite selection",b.op)
            k,size,guard,score,fallback = a
            _require(size.op=="literal" and 0<=size.value<=4,b.path,"0..4 alternatives",size.op)
            read(score)
            arms = []
            for i in range(size.value):
                child = {**env,k:integer(i)}
                arms.append((read(guard,child),go(state=child)))
            code = alternatives(arms,go(b.alternate) if fallback else "Round.stuck").replace("Code.","Round.")
        require(len(code)<=160000,"E_BUDGET",b.path,"bounded proof expression",len(code))
        return f"(Round.tick {code})"

    def generate(self, *, trials=(), parts=None):
        self.visits = self.longest = 0
        step = self.walk(self.blocks[self.head].next,self.env,self.initial)
        p,d = self.problem,self.decision
        checks = Expectations()
        names = []
        chunks = ["""import ORProof.StackRefinement
open ORProof.StackMachine ORProof.StackRefinement
open ORProof.FamilyCost ORProof.VectorFold
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
"""]
        def depend(ns,*decls):
            checks.require(ns,*decls)
            names.extend(f"ORProof.{ns}.{v}" for v in decls)

        def define(name,kind,value):
            checks.data(name,kind,value)
            chunks.append(f"def {name} : {kind} := {value}\n")

        def theorem(name,statement,proof):
            checks.theorem(name,statement)
            names.append(name)
            chunks.append(f"theorem {name} : {statement} := {proof}\n")

        depend("FamilyCost","sound","compute_exact")
        depend("VectorFold","readNat","advance","extendRound","Model.write","Model.obligations","Model.sound")
        rows = range(len(self.resources))
        chunks.append("inductive Resource where\n"+"".join(f"  | r{i}\n" for i in rows))
        chunks.append("structure Inputs where\n"+"".join(
            f"  i{i} : "+("List Int" if isinstance(v.kind,Vector) else "Int")+"\n"
            for i,v in enumerate(p.params)))
        chunks.append("structure Regs where\n"+"".join(f"  v{i} : Int\n" for i in range(len(self.regs))))
        valid, hints = [],[]
        for j,v in enumerate(p.params):
            key = self.params[v.name]
            if v.kind=="Nat":
                valid.append(f"(0 ≤ {key})")
            if isinstance(v.kind,Vector):
                valid.append(f"({key}.length = {self.n})")
                if v.kind.element=="Nat":
                    valid.append(f"({key}.all (fun x => decide (0 ≤ x)) = true)")
                    hints.append(f"    have hn{j} : 0 ≤ {key}.getD i 0 := readNat "
                                 f"(by rw [hp{len(valid)-2}]; exact hi) hp{len(valid)-1}")
        for j,t in enumerate(p.assumptions):
            if t.op=="<=" and t.args[0].op=="maximum":
                size,body,default = t.args[0].args
                _require(global_ref(size,self.length),t.path,"maximum over current indices",size.op)
                f = expr(body,self.params,decision=d.name)
                fallback,limit = expr(default,self.params),expr(t.args[1],self.params)
                valid.append(f"(maximum {self.n} (fun i => {f}) {fallback} ≤ {limit})")
                hints.append(f"    have hm{j} := atMost hi hp{len(valid)-1}")
            else:
                valid.append(expr(t,self.params))
        depend("VectorFold","atMost","Round.evaluated","Model.suffix","Model.execute_iff")
        define("validInput","Inputs → Prop","fun p => "+_and(valid))
        lo,hi = d.domain
        dom = [f"{integer(lo)} ≤ x",f"x ≤ {integer(hi)}"]
        if d.kind.element=="Nat":
            dom.append("0 ≤ x")
        define("domain","Int → Prop","fun x => "+_and(dom))
        inv = [expr(t,self.env) for t in self.invariants]
        inv += [f"(0 ≤ {self.regs[k]})" for k,kind,_ in self.proc.layout if k in self.regs and kind=="Nat"]

        def cases(column):
            if not self.resources:
                return "nomatch r"
            return "match r with\n"+"".join(f"  | .r{j} => {self.resources[j][column]}\n" for j in rows)
        define("amount","Regs → Resource → Int","fun s r => "+cases(2))
        define("capacity","Inputs → Resource → Int","fun p r => "+cases(1))
        define("delta","Inputs → Resource → Column","fun p r i x => "+cases(0))
        define("model","Inputs → Model Regs Resource",f"""fun p => {{
  n := {self.n}
  seed := {self.registers(self.seed)}
  initial := {self.initial}
  step := fun i s => {step}
  inv := fun i s => {_and(inv)}
  exit := fun s => let i := {self.n}; decide ({self.exit})
  domain := domain
  contribution := delta p
  limit := capacity p
  used := amount
  maximize := {str(p.direction=="maximize").lower()}
  optimize := {str(self.optimize).lower()}
  score := fun i x => {self.score}
  setup := {self.head}
  perItem := {self.longest}
  finish := {self.finish}
}}""")
        compare = ""
        split = ""
        if self.optimize or self.comparison:
            values = range(lo,hi+1)
            compare = "  have finite (y : Int) (hy : domain y) : "+" ∨ ".join(
                f"y = {integer(x)}" for x in values)+" := by unfold domain at hy; omega\n"
            split = " | (intro y h; rcases finite y h with "+" | ".join("rfl" for _ in values)+")"
        unpack = ("rcases hp with ⟨"+", ".join("hp"+str(i) for i in range(len(valid)))+"⟩"
                  if len(valid)>1 else "skip")
        solve = ("    repeat' first | (apply And.intro) | (intro r; cases (r : Resource))"+split+
                 " | (intro) | (solve | simp [model,domain,amount,capacity,delta,Model.better] at * <;> omega)")
        theorem("prefixLaws","∀ p, validInput p → (model p).Laws",f"""by
  intro p hp
  unfold validInput at hp
  {unpack}
{compare}  constructor
  · simp only [model]
{solve}
  · intro r; cases r <;> simp [model,amount] <;> omega
  · intro i s hi hs
{chr(10).join(hints)}
    simp only [model,Round.safe,Model.localPost,decide_eq_true_eq] at hi hs ⊢
{solve}
  · intro s hs
    simp only [model,decide_eq_true_eq] at hs ⊢
{solve}
""")
        theorem("familyBound","""∀ p, validInput p →
    Total (model p).body (model p).start ∧ (∃ y n, Runs (model p).body (model p).start y n) ∧
    ∀ y n, Runs (model p).body (model p).start y n →
      (model p).result y ∧ n ≤ (model p).bound""",
                "fun p h => (model p).sound (prefixLaws p h)")
        entry = dict(procedure=self.proc.name,head=-1,constant=self.head+1+self.finish,
                     rank=0,inputs={self.length:self.longest+1})
        quality = ""
        proof = ""
        if self.optimize:
            order = "≥" if p.direction=="maximize" else "≤"
            quality = (f" ∧ ∀ z, (model p).feasible z → sum (model p).score y {self.n} "
                       f"{order} sum (model p).score z {self.n}")
            proof = "\n  exact h.2 rfl"
        theorem("decisionBound",f"""∀ p, validInput p →
    ∀ y n, Runs (model p).body (model p).start y n →
      (model p).feasible y ∧ n ≤ {entry['constant']} + {self.n} * {entry['inputs'][self.length]}{quality}""",
                f"""by
  intro p hp y n run
  obtain ⟨h,b⟩ := (familyBound p hp).2.2 y n run
  refine ⟨h.1, ?_⟩
  {'constructor' if self.optimize else 'skip'}
  · simp only [Model.bound, Model.cost, model] at b
    omega{proof}
""")
        if self.comparison:
            self.comparison.emit(define,theorem,depend,unpack,"\n".join(hints),compare,split)
        theorem("directExecution","""∀ p, validInput p →
    ∃ rs, (model p).execute = some rs ∧ rs ≠ [] ∧
      ∀ y n, (y,n) ∈ rs ↔ Runs (model p).body (model p).start y n""",
                """by
  intro p hp
  obtain ⟨rs,eq,mem⟩ := (model p).execute_iff (prefixLaws p hp)
  obtain ⟨y,n,run⟩ := (familyBound p hp).2.1
  exact ⟨rs,eq,List.ne_nil_of_mem ((mem y n).mpr run),mem⟩""")
        if self.comparison:
            theorem("directGuarantee",f"""∀ p, validInput p →
    ∃ rs, (model p).execute = some rs ∧ rs ≠ [] ∧
    ∀ y n, (y,n) ∈ rs → (model p).feasible y ∧
      n ≤ {entry['constant']} + {self.n} * {entry['inputs'][self.length]} ∧
      ∀ z, (model p).feasible z →
        quality (sum (model p).score y (model p).n) (sum (model p).score z (model p).n)""",
                    """by
  intro p hp
  obtain ⟨rs,eq,live,mem⟩ := directExecution p hp
  refine ⟨rs,eq,live,?_⟩
  intro y n hit
  have run := (mem y n).mp hit
  obtain ⟨feasible,bound⟩ := decisionBound p hp y n run
  exact ⟨feasible,bound,globalComparison p hp y n run⟩""")
        if parts is not None:
            parts.mark("family",chunks,names,checks)
        Refinement(self,expr,step).emit(define,theorem,depend,unpack,hints)
        if parts is not None:
            parts.mark("stack",chunks,names,checks)
        if trials:
            depend("StackPaths","certified","coverage")
        for i,(instance,enc,raw,contract,bundle) in enumerate(trials):
            inputs = dict(instance.parameters)
            values = [array(integer(x) for x in inputs[v.name]) if isinstance(v.kind,Vector)
                      else integer(inputs[v.name]) for v in p.params]
            define(f"input{i}","Inputs","(Inputs.mk "+" ".join(values)+")")
            keys = literal(REPORT.encode(enc.keys(),"/keys").decode())
            tree = literal(REPORT.encode(bundle,"/tree").decode())
            define(f"cfg{i}","ORProof.StackMachine.Program",f"readStackMachine {keys} {literal(raw)}")
            theorem(f"sameMachine{i}",f"cfg{i} = machine input{i}","rfl")
            define(f"paths{i}","ORProof.StackPaths.Bundle","readStackPaths "+tree)
            define(f"all{i}","Bool","readActionContract "+literal(contract))
            decide = 'by first | decide +kernel | fail "ORPROOF_VECTOR_REJECTED"'
            theorem(f"stack{i}",f"ORProof.StackPaths.Certified cfg{i} all{i} paths{i}",
                    f"ORProof.StackPaths.certified ({decide})")
            cells = {v.name:f"input{i}.i{j}" if isinstance(v.kind,Vector) else f"[input{i}.i{j}]"
                     for j,v in enumerate(p.params)}
            bound = entry["constant"] + entry["inputs"][self.length]*inputs[self.length]
            fuel = 16*(1+bundle["maxSteps"])
            theorem(f"matches{i}",f"""all{i} = true ∧ validInput input{i} ∧
    cfg{i}.inputs = {array(cells[k] for k in enc.params)} ∧
    (model input{i}).bound = {bound} ∧
    (model input{i}).execute.map (fun rs => rs.map (fun r => ([r.1],r.2))) =
      some (paths{i}.paths.map (fun r => (r.answer,r.events.length))) ∧
    (compute (model input{i}).body {fuel} (model input{i}).start).map
      (fun rs => rs.map (fun r => ([r.1],r.2))) =
    some (paths{i}.paths.map (fun r => (r.answer,r.events.length)))""",
                    f"by\n  unfold validInput\n  exact ({decide})")
        if trials and parts is not None:
            parts.mark("trials",chunks,names,checks)
        chunks.extend(f"run_cmd ORProof.audit `{n}\n" for n in names)
        return (*checks.attach("".join(chunks),names),[entry])
