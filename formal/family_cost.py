"""Lift scalar procedure entries and loop heads into recursive proof obligations."""
from dataclasses import dataclass

from core.dependencies import loop_writes
from core.math import Diagnostic
from core.revision import require
from core.wire import REPORT
from formal.expected import Expectations, literal
from formal.loops import _expr, _and, _require
from formal.path_goals import _record
from formal.potentials import synthesize


@dataclass(frozen=True)
class Value:
    text: str
    hint: object


def number(i):
    import z3
    return Value(f"({i} : Int)", z3.IntVal(i))


def var(name):
    import z3
    return Value(name, z3.Int(name))


def term(t, env):
    """The solver only sees the hint. The Lean term comes from the typed source."""
    import z3
    text = _expr(t, {k:v.text for k,v in env.items()})
    require(len(text) <= 8192, "E_BUDGET", t.path, "short linear expression", len(text))
    ops = {"+":lambda x,y:x+y, "-":lambda x,y:x-y, "*":lambda x,y:x*y,
           "<":lambda x,y:x<y, "<=":lambda x,y:x<=y, "==":lambda x,y:x==y,
           "or":z3.Or, "and":z3.And}

    def symbolic(x):
        if x.op == "global":
            return env[x.value].hint
        if x.op == "literal":
            return z3.BoolVal(x.value) if type(x.value) is bool else z3.IntVal(x.value)
        return ops[x.op](*(symbolic(y) for y in x.args))

    return Value(text, symbolic(t))


def natural(x):
    return Value(f"(0 ≤ {x.text})", x.hint >= 0)


def conjunction(xs):
    import z3
    return Value("("+_and([x.text for x in xs])+")", z3.And(*[x.hint for x in xs]))


def test(cond, yes, no="Code.stuck"):
    return f"(Code.test (decide ({cond})) {yes} {no})"


def alternatives(arms, fallback):
    """Reach all enabled arms, neither duplicating actions nor enabling a false guard."""
    if not arms:
        return fallback
    (guard, body), *more = arms
    if not more:
        return test(guard, body, fallback)
    other = " ∨ ".join(g for g,_ in more)
    left = test(other, f"(Code.both {body} {alternatives(more, 'Code.stuck')})", body)
    return test(guard, left, alternatives(more, fallback))


@dataclass
class Cut:
    index: int
    proc: object
    pc: int
    writes: tuple
    offset: int

    @property
    def label(self):
        return f"Site.c{self.index}"

    @property
    def rank(self):
        return self.proc.decreases if self.pc < 0 else self.proc.blocks[self.pc].args[2]


class Generator:
    def __init__(self, program, task):
        try:
            import z3
        except (ImportError, OSError) as exc:
            raise Diagnostic("E_CAPABILITY", "/potential", "local Z3 backend", "missing") from exc
        self.z = z3
        c, m = task.contract, task.computation
        _require(task.trust == "lean" and c.scope == "family" and c.actions == "all" and
                 c.stop == "solution" and c.steps is None and [g.kind for g in c.guarantees] == ["optimal"],
                 "/contract", "all-action optimal family", c.id)
        _require(m.stream is None and not m.oracles and all(o.when == "start" for o in m.observations)
                 and all(v is None for _,v in m.limits) and task.algorithm_class.membership == "total",
                 "/analysis", "unlimited offline total program", m.id)
        self.problem = p = c.problem
        _require(program.problem == p.id and p.params and len(p.decisions) == 1 and
                 all(x.kind in ("Nat","Int") for x in (*p.params,*p.decisions)),
                 "/problem", "matching scalar integer problem", p.id)
        self.inputs = {d.name:var(f"p.i{i}") for i,d in enumerate(p.params)}
        self.valid = conjunction([natural(self.inputs[d.name]) for d in p.params if d.kind == "Nat"]+
                                 [term(t,self.inputs) for t in p.assumptions])
        self.width = max(len(proc.layout) for proc in program.procedures)
        self.cuts, self.rows, self.visits, self.dimension = {}, [], 0, 0
        for proc in program.procedures:
            _require(all(k in ("Int","Nat") for _,k,_ in proc.layout) and
                     proc.result in (None,"Int","Nat"), "/procedure", "scalar locals and result", proc.name)
            for pc in [-1]+[i for i,b in enumerate(proc.blocks) if b.op == "while"]:
                writes = tuple(loop_writes(proc,pc)) if pc >= 0 else ()
                cut = Cut(len(self.cuts), proc, pc, writes, self.dimension)
                self.cuts[proc.name,pc] = cut
                self.dimension += 1 + int(cut.rank is not None) + len(p.params)
        require(self.dimension <= 128, "E_BUDGET", "/potential", "at most 128 weights", self.dimension)
        self.entry = self.cuts[program.procedures[0].name,-1]

    def store(self, env, out=None):
        values = [env.get("@"+str(i),number(0)).text for i in range(self.width)]
        return "(Store.mk "+" ".join([*values, out.text if out else "0"])+")"

    def state(self, cut):
        return {**self.inputs, **{k:var("s.v"+k[1:]) for k,_,_ in cut.proc.layout}}

    def features(self, cut, env):
        rank = [] if cut.rank is None else [term(cut.rank, env)]
        return dict(enumerate([number(1), *rank, *self.inputs.values()], cut.offset))

    def pre(self, cut, env):
        proc = cut.proc
        items = [self.valid, *[natural(env[k]) for k,t,_ in proc.layout if t == "Nat"]]
        items.extend(term(t,env) for t in proc.requires)
        if proc.decreases is not None:
            items.append(natural(term(proc.decreases,env)))
        if cut.pc >= 0:
            _, inv, rank = proc.blocks[cut.pc].args
            items.extend(term(t,env) for t in inv)
            items.append(natural(term(rank,env)))
        return conjunction(items)

    def optimal(self, x):
        d, = self.problem.decisions
        lo,hi = d.domain

        def candidate(value):
            env = {**self.inputs, d.name:value}
            bounds = [f"({lo} : Int) ≤ {value.text}", f"{value.text} ≤ ({hi} : Int)"]
            if d.kind == "Nat":
                bounds.append(natural(value).text)
            return _and(bounds+[term(t,env).text for t in self.problem.constraints]), term(self.problem.objective,env).text

        a,u = candidate(x)
        b,v = candidate(var("competitor"))
        if self.problem.direction == "maximize":
            u,v = v,u
        return f"(({a}) ∧ ∀ competitor : Int, ({b}) → {u} ≤ {v})"

    def post(self, cut, env, name):
        proc = cut.proc
        if cut.pc >= 0:
            # Only live-through writable slots are exported by a loop.
            after = {**env, **{k:var(name+".v"+k[1:]) for k in cut.writes}}
            guard = term(proc.blocks[cut.pc].args[0],after)
            return conjunction([self.pre(cut,after),Value("(¬ "+guard.text+")", self.z.Not(guard.hint))])
        result = var(name+".out")
        if proc.result is None:
            return Value(self.optimal(result), None)
        items = [natural(result)] if proc.result == "Nat" else []
        return conjunction(items+[term(t,dict(env,result=result)) for t in proc.ensures])

    def charge(self, path, calls, ticks):
        values = {i:v.hint for i,v in self.features(self.site, self.start).items()}
        for cut, env in calls:
            for i,v in self.features(cut,env).items():
                values[i] = values.get(i,self.z.IntVal(0))-v.hint
        self.rows.append((path,values,ticks))

    def invoke(self, target, args, path, calls):
        # Decrease concerns just this dependency. The full leaf charge adds siblings.
        self.charge(path, [(target,args)], 1)
        name = f"r{self.visits}"
        hyp = self.post(target,args,name)
        start = f"(Code.invoke ({target.label} {self.store(args)}) (fun {name} => "
        return name,start,self.z.And(path,hyp.hint),[*calls,(target,args)]

    def walk(self, pc, env, path, calls, ticks, depth=0):
        proc = self.site.proc
        self.visits += 1
        require(self.visits <= 512 and depth <= 128, "E_BUDGET", "/graph",
                "bounded expansion between cuts", self.visits)
        _require(0 <= pc < len(proc.blocks), "/edge", "bound instruction", pc)
        b = proc.blocks[pc]
        op, a = b.op,b.args

        def go(index=b.next, state=env, guard=path, children=calls, cost=ticks+1):
            return self.walk(index, state, guard, children, cost, depth+1)

        def tick(code):
            require(len(code) <= 220000, "E_BUDGET", b.path, "bounded segment", "too large")
            return "(Code.tick "+code+")"

        if op == "while":
            target = self.cuts[proc.name,pc]
            if pc == self.site.pc:
                # Recurring activation inherits only the slots in the write footprint.
                child = {**self.start, **{k:env[k] for k in target.writes}}
                reduced = f"{term(target.rank,child).text} < {term(target.rank,self.start).text}"
                name,begin,_,pending = self.invoke(target,child,path,calls)
                self.charge(path,pending,ticks)
                return test(reduced,begin+f"(Code.done {name})))")
            name,begin,guard,pending = self.invoke(target,env,path,calls)
            after = {**env, **{k:var(name+".v"+k[1:]) for k in target.writes}}
            return begin+go(b.alternate,after,guard,pending,ticks)+"))"
        if op == "return":
            _require(self.site.pc == -1, b.path, "return outside loop", op)
            x = term(a[0] if proc.result is not None else a[0][1],env)
            self.charge(path,calls,ticks+1)
            return tick(f"(Code.done {self.store({},x)})")
        if op == "call":
            slot,callee,actual,recursive = a
            target = self.cuts[callee,-1]
            child = {**self.inputs, **{k:number(0) for k,_,_ in target.proc.layout}}
            child.update({k:term(x,env) for (k,_),x in zip(target.proc.params,actual)})
            name,begin,guard,pending = self.invoke(target,child,path,calls)
            tail = go(state={**env, slot:var(name+".out")},guard=guard,children=pending)
            invoke = begin+tail+"))"
            if recursive:
                _require(proc.decreases and target.rank, b.path, "recursive ranks", callee)
                invoke = test(f"{term(target.rank,child).text} < {term(proc.decreases,env).text}",invoke)
            return tick(invoke)
        if op in ("state","let"):
            _require(a[2] is None,b.path,"scalar binding",op)
            return tick(go(state={**env,a[0]:term(a[1],env)}))
        if op == "update":
            _require(all(idx is None for _,idx,_ in a),b.path,"scalar parallel writes",op)
            return tick(go(state={**env, **{k:term(x,env) for k,_,x in a}}))
        if op in ("if","assert"):
            cond = term(a[0],env)
            yes = go(guard=self.z.And(path,cond.hint))
            no = go(b.alternate,guard=self.z.And(path,self.z.Not(cond.hint))) if op=="if" else "Code.stuck"
            return tick(test(cond.text,yes,no))
        if op == "phase":
            return tick(go())
        _require(op=="choose", b.path, "integer control block", op)
        slot,size,guard,score,fallback = a
        _require(size.op=="literal" and 0 <= size.value <= 4, b.path, "0..4 constant alternatives", size.op)
        # A total integer score changes only the default, never the allowed domain.
        term(score,env)
        arms,conditions = [],[]
        for i in range(size.value):
            child = {**env,slot:number(i)}
            enabled = term(guard,child)
            conditions.append(enabled.hint)
            arms.append((enabled.text,go(state=child,guard=self.z.And(path,enabled.hint))))
        empty = self.z.And(path,self.z.Not(self.z.Or(*conditions)))
        no = go(b.alternate,guard=empty) if fallback else "Code.stuck"
        return tick(alternatives(arms,no))

    def body(self, site):
        self.site = site
        self.start = s = self.state(site)
        path = self.pre(site,s).hint
        self.charge(path,[],0)
        if site.pc < 0:
            return self.walk(site.proc.entry,s,path,[],0)
        b = site.proc.blocks[site.pc]
        g = term(b.args[0],s)
        self.charge(self.z.And(path,self.z.Not(g.hint)),[],1)
        run = self.walk(b.next,s,self.z.And(path,g.hint),[],1)
        return "(Code.tick "+test(g.text,run,"(Code.done s)")+")"

    def generate(self, supplied=None, *, trials=(), parts=None):
        self.rows.clear()
        self.visits = 0
        sites = list(self.cuts.values())
        bodies = [self.body(c) for c in sites]
        require(sum(map(len,bodies)) <= 220000, "E_BUDGET", "/code", "bounded proof source", "too large")
        try:
            coeff = synthesize(self.rows,self.dimension,len(self.inputs)) if supplied is None else supplied
        except self.z.Z3Exception as exc:
            raise Diagnostic("E_BACKEND", "/potential", "linear solver result", "unavailable") from exc
        require(len(coeff) == self.dimension and all(type(n) is int and 0 <= n <= 10**9 for n in coeff),
                "E_ENCODING", "/weights", "nonnegative integer coefficients", "invalid")
        checks = Expectations()
        names = ["ORProof.FamilyCost."+n for n in ("progress","segment","sound","resume_spec","compute_exact")]
        checks.require("FamilyCost","progress","segment","sound","resume_spec","compute_exact")
        chunks = ["""import ORProof.FamilyCost
import ORProof.StackPaths
open ORProof.FamilyCost
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
""",_record("Inputs","i",len(self.inputs)), _record("Store","v",self.width)+"  out : Int\n",
                  "inductive Site where\n"+"".join(f"  | c{i} (s : Store)\n" for i in range(len(sites)))]

        def define(name,kind,value):
            checks.data(name,kind,value)
            chunks.append(f"def {name} : {kind} := {value}\n")

        def thm(name,statement,proof):
            checks.theorem(name,statement)
            names.append(name)
            chunks.append(f"theorem {name} : {statement} := {proof}\n")

        def cases(rows):
            return "fun p site => match site with\n"+"".join(
                f"  | {c.label} s => {r}\n" for c,r in zip(sites,rows))

        ceilings, report = [],[]
        for c in sites:
            terms = self.features(c,self.state(c))
            formula = " + ".join(f"{coeff[i]} * {v.text}" for i,v in terms.items() if coeff[i]) or "0"
            ceilings.append(formula)
            report.append(dict(procedure=c.proc.name,head=c.pc,constant=coeff[c.offset],
                               rank=coeff[c.offset+1] if c.rank is not None else 0,
                               inputs={name:coeff[c.offset+1+int(c.rank is not None)+j]
                                       for j,name in enumerate(self.inputs)}))
        define("body","Inputs → Site → Code Site Store",cases(bodies))
        define("before","Inputs → Site → Prop",cases([self.pre(c,self.state(c)).text for c in sites]))
        define("after","Inputs → Site → Store → Prop",cases([
            "fun r => "+self.post(c,self.state(c),"r").text for c in sites]))
        define("budget","Inputs → Site → Int",cases(ceilings))
        define("specification","Inputs → Spec Site Store","fun p => ⟨before p, after p, budget p⟩")
        define("validInput","Inputs → Prop","fun p => "+self.valid.text)
        define("optimal","Inputs → Int → Prop","fun p x => "+self.optimal(var("x")))
        define("initial","Site",f"({self.entry.label} {self.store({})})")
        thm("localCuts","∀ p, Obligations (body p) (specification p)","""by
  intro p site h
  cases site <;>
    simp only [specification, before, after, budget, body, wp, decide_eq_true_eq] at * <;>
    repeat' first | (intro) | (apply And.intro) | (exact True.intro) | omega
""")
        thm("entryValid","∀ p, validInput p → before p initial",
            "by intro p h; simp [validInput, before, initial] at * <;> first | (exact True.intro) | omega")
        thm("familyBound","""∀ p, validInput p →
    Total (body p) (body p initial) ∧
    (∃ r n, Runs (body p) (body p initial) r n) ∧
    ∀ r n, Runs (body p) (body p initial) r n → optimal p r.out ∧ (n : Int) ≤ budget p initial""",
            """by
  intro p hp
  obtain ⟨safe,all⟩ := sound (localCuts p) initial (entryValid p hp)
  exact ⟨safe, progress safe, all⟩""")
        if parts is not None:
            parts.mark("family",chunks,names,checks)
        if trials:
            checks.require("StackPaths","certified","coverage")
            names.extend(["ORProof.StackPaths.certified","ORProof.StackPaths.coverage"])
        for i, (instance, enc, raw, contract, bundle) in enumerate(trials):
            inputs = dict(instance.parameters)
            define(f"input{i}", "Inputs", "(Inputs.mk "+" ".join(number(inputs[k]).text for k in self.inputs)+")")
            keys = literal(REPORT.encode(enc.keys(), "/keys").decode())
            observed = literal(REPORT.encode(bundle, "/tree").decode())
            define(f"cfg{i}", "ORProof.StackMachine.Program", f"readStackMachine {keys} {literal(raw)}")
            define(f"paths{i}", "ORProof.StackPaths.Bundle", "readStackPaths "+observed)
            define(f"all{i}", "Bool", "readActionContract "+literal(contract))
            entry = report[0]
            bound = entry["constant"]+sum(inputs[k]*w for k,w in entry["inputs"].items())
            fuel = 16*(1+bundle["maxSteps"])
            decide = 'by first | decide +kernel | fail "ORPROOF_FAMILY_REJECTED"'
            thm(f"stack{i}",f"ORProof.StackPaths.Certified cfg{i} all{i} paths{i}",
                f"ORProof.StackPaths.certified ({decide})")
            order = {k:n for n,k in enumerate(self.inputs)}
            cells = ", ".join(f"[input{i}.i{order[k]}]" for k in enc.params)
            thm(f"matches{i}",f"""all{i} = true ∧ validInput input{i} ∧ cfg{i}.inputs = [{cells}] ∧
    budget input{i} initial = ({bound} : Int) ∧
    (compute (body input{i}) {fuel} (body input{i} initial)).map
      (fun rs => rs.map (fun r => ([[r.1.out]], r.2))) =
    some (paths{i}.paths.map (fun r => (r.answer,r.events.length)))""",
                "by\n  unfold validInput\n  exact ("+decide+")")
        if trials and parts is not None:
            parts.mark("trials",chunks,names,checks)
        chunks.append("".join(f"run_cmd ORProof.audit `{n}\n" for n in names))
        return (*checks.attach("".join(chunks),names), report)
