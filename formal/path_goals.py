"""Generate path-sensitive Lean obligations from the typed control-flow graph."""
from core.math import Diagnostic, identity
from .loops import _and, _expr, _require

HEADER = """import ORProof.Paths
open ORProof.Paths
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false
"""


def _record(name, prefix, count):
    return f"structure {name} where\n"+"".join(f"  {prefix}{i} : Int\n" for i in range(count))


def _shape(program, task):
    c, m = task.contract, task.computation
    _require(task.trust=="lean" and c.scope=="family" and c.actions in ("all","fixed") and
             c.stop=="solution" and c.steps is None and [g.kind for g in c.guarantees]==["optimal"],
             "/contract","family optimal solution with Lean proof",c.id)
    _require(m.stream is None and all(o.when=="start" for o in m.observations)
             and all(v is None for _,v in m.limits),"/analysis","offline, unbounded computation",m.id)
    _require(task.algorithm_class.membership=="total","/analysis/algorithm_class/membership",
             "total, without a determinism obligation",task.algorithm_class.membership)
    p = c.problem
    _require(p.params and len(p.decisions)==1 and
             all(d.kind in ("Nat","Int") for d in (*p.params,*p.decisions)),
             "/problem","integer parameters and one integer decision",p.id)
    proc,*helpers = program.procedures
    _require(not helpers and proc.entry==0,"/procedures","one main procedure",len(helpers))
    heads = [i for i,b in enumerate(proc.blocks) if b.op=="while"]
    _require(len(heads)==1 and heads[0]>0,"/body","initialization and one loop",heads)
    index = heads[0]
    _require(len(proc.layout)==index,"/body","all locals declared before the loop",proc.layout)
    for pc,b in enumerate(proc.blocks[:index]):
        _require(b.op in ("state","let") and b.next==pc+1 and b.args[2] is None and
                 b.args[1].kind in ("Nat","Int"),b.path,"scalar initialization",b.op)
    return proc,index


class Generator:
    """Each leaf gets only its own hypotheses. The final proof consumes both arms."""
    def __init__(self, program, task):
        self.proc,self.head = _shape(program,task)
        problem = task.contract.problem
        self.nodes = []
        self.visits = 0
        self.inputs = {d.name:f"p.i{i}" for i,d in enumerate(problem.params)}
        self.slots = {slot:f"s.v{i}" for i,(slot,_,_) in enumerate(self.proc.layout)}
        self.header = HEADER + _record("Inputs","i",len(self.inputs)) + _record("Store","v",len(self.slots))
        self.assumptions = _and([f"0 ≤ {self.inputs[d.name]}" for d in problem.params if d.kind=="Nat"]+
                                [_expr(t,self.inputs) for t in problem.assumptions])
        self.entry = dict(self.inputs)
        for b in self.proc.blocks[:self.head]:
            self.entry[b.args[0]] = self.expression(b.args[1],self.entry)
        self.state = {**self.inputs, **self.slots}
        self.loop = self.proc.blocks[self.head]
        self.guard, self.inv, self.rank = self.loop.args
        decision = problem.decisions[0]
        lo, hi = decision.domain

        def feasible(x):
            env = {**self.inputs,decision.name:x}
            return _and([f"({lo} : Int) ≤ {x}", f"{x} ≤ ({hi} : Int)"]+
                        [_expr(t,env) for t in problem.constraints])

        def cost(x):
            return _expr(problem.objective,{**self.inputs,decision.name:x})

        def post(x):
            a,b = (x,"y") if problem.direction=="minimize" else ("y",x)
            return feasible(x), f"{cost(a)} ≤ {cost(b)}"
        self.post = post

    @staticmethod
    def expression(term, env):
        value = _expr(term,env)
        _require(len(value)<=16384,term.path,"bounded scalar expansion",len(value))
        return value

    def invariant(self, env):
        return _and([f"({self.assumptions})"]+
                    [f"0 ≤ {env[k]}" for k,t,_ in self.proc.layout if t=="Nat"]+
                    [_expr(t,env) for t in self.inv])

    def store(self, env):
        return "(Store.mk "+" ".join(env[k] for k in self.slots)+")"

    def goal(self, kind, path, ctx, claim, *, hole=None, origin=None, proof=None):
        # Context entries are explicit binders, hypotheses, or no-action hypotheses.
        params, args, facts = ["(p : Inputs)"], ["p"], []
        if kind!="init":
            params.append("(s : Store)")
            args.append("s")
        for name,ty,absence in ctx:
            params.append(f"({name} : {ty})")
            args.append(name)
            if absence:
                n,g = absence
                for a in range(n):
                    facts.append(f"  have neg{name}_{a} : ¬enabled {n} {g} {a} := fun ha => {name} ⟨{a}, ha⟩")
        if proof is None:
            proof = "\n".join(["by",*facts,"  try simp only [enabled] at *","  omega"])
        proposition = " ".join(params)+" : "+claim
        node = dict(kind=kind,path=path,context=[dict(name=k,type=t) for k,t,_ in ctx],
                    proposition=proposition,proof=proof,hole=hole,route=origin or [])
        # The proof text and the type contain only generated symbols and typed literals.
        node["label"] = "fact"+identity("path.declaration",[proposition,proof])[:32]
        self.nodes.append(node)
        return "("+" ".join([node["label"],*args])+")"

    def walk(self, pc, env, ctx, route):
        self.visits += 1
        _require(self.visits<=1024 and len(ctx)<=96 and len(route)<=256,"/body","finite path expansion budget",self.visits)
        if pc==self.head:
            path = route[-1]["path"]
            inv = self.goal("preserve",path,ctx,self.invariant(env),origin=route)
            decrease = self.goal("rank_decrease",path,ctx,
                                  f"{_expr(self.rank,env)} < {_expr(self.rank,self.state)}",origin=route)
            self.nodes[-1]["rank_source"] = self.loop.path+"/3"
            return f"(Tree.back {self.store(env)})",f"(And.intro {inv} {decrease})"
        _require(0<=pc<len(self.proc.blocks),"/body","reachable block",pc)
        b = self.proc.blocks[pc]
        path = b.path
        extend = lambda edge: [*route,dict(path=path,edge=edge)]
        h = f"h{len(ctx)}"
        if b.op=="update":
            # Every right-hand side observes the pre-update environment.
            after = env.copy()
            for slot,index,rhs in b.args:
                _require(index is None,path,"scalar write",index)
                after[slot] = self.expression(rhs,env)
            return self.walk(b.next,after,ctx,extend("next"))
        if b.op=="return":
            x = _expr(b.args[0][1],env)
            feasible,optimal = self.post(x)
            a = self.goal("exit_feasible",path,ctx,feasible,origin=route)
            z = self.goal("exit_optimal",path,[*ctx,("y","Int",None),(h,self.post("y")[0],None)],
                          optimal,origin=route)
            return f"(Tree.answer {x})",f"(And.intro {a} (fun y {h} => {z}))"
        if b.op=="hole":
            mark = self.goal("fill",path,ctx,"False",hole=b.args[0],origin=route)
            self.nodes[-1]["visible"] = [[k,t,w] for k,t,w in b.args[1]]
            return "Tree.stuck",mark
        if b.op in ("while","if","assert"):
            test = _expr(b.args[0],env)
            yes,hy = self.walk(b.next,env,[*ctx,(h,test,None)],extend("then"))
            if b.op=="assert":
                no = "Tree.stuck"
                hn = self.goal("assertion",path,[*ctx,(h,f"¬({test})",None)],"False",origin=route)
            else:
                no,hn = self.walk(b.alternate,env,[*ctx,(h,f"¬({test})",None)],extend("else"))
            return (f"(Tree.test ({test}) {yes} {no})",
                    f"(And.intro (fun {h} => {hy}) (fun {h} => {hn}))")
        _require(b.op=="choose",path,"update, branch, choice, assertion, hole or return",b.op)
        slot,extent,guard,score,fallback = b.args
        _require(extent.op=="literal" and 0<=extent.value<=64,extent.path,"literal 0..64",extent.op)
        n = extent.value
        a = f"a{len(ctx)}"
        candidate = {**env,slot:a}
        g = f"(fun {a} : Int => {_expr(guard,candidate)})"
        if score.op=="score_hole":
            self.goal("selector",path+"/4",ctx,"False",hole=score.value,origin=route)
            self.nodes[-1]["visible"] = list(candidate)
        else:
            try:
                f = f"(fun {a} : Int => {_expr(score,candidate)})"
            except Diagnostic as exc:
                self.goal("selector",path+"/4",ctx,"False",origin=route)
                self.nodes[-1]["unsupported"] = exc.record()
            else:
                self.goal("selector",path+"/4",ctx,f"Selection {n} {g} {f}",
                          proof="selector _ _ _",origin=route)
        self.nodes[-1]["domain"] = dict(slot=slot,extent=n,guard=g,fallback=fallback)
        permitted = [*ctx,(a,"Int",None),(h,f"enabled {n} {g} {a}",None)]
        some,hs = self.walk(b.next,candidate,permitted,extend("allowed"))
        empty = [*ctx,(h,f"¬∃ a, enabled {n} {g} a",(n,g))]
        if fallback:
            none,hn = self.walk(b.alternate,env,empty,extend("fallback"))
        else:
            none = "Tree.stuck"
            hn = self.goal("progress",path+"/3",empty,"False",origin=route)
        return (f"(Tree.offer {n} {g} (fun {a} => {some}) {none})",
                f"(And.intro (fun {a} {h} => {hs}) (fun {h} => {hn}))")

    def generate(self):
        inv = self.invariant(self.state)
        rank = _expr(self.rank,self.state)
        init = self.goal("init","/body",[("hi",self.assumptions,None)],self.invariant(self.entry))
        ctx = [("hi",inv,None)]
        natural = self.goal("rank_nonnegative",self.loop.path+"/3",ctx,f"0 ≤ {rank}")
        test = _expr(self.guard,self.state)
        yes,hy = self.walk(self.loop.next,self.state,[*ctx,("ht",test,None)],
                           [dict(path=self.loop.path,edge="then")])
        no,hn = self.walk(self.loop.alternate,self.state,[*ctx,("ht",f"¬({test})",None)],
                          [dict(path=self.loop.path,edge="else")])
        tree = f"(Tree.test ({test}) {yes} {no})"
        paths = f"(And.intro (fun ht => {hy}) (fun ht => {hn}))"
        feasible,optimal = self.post("x")
        defs = f"""
def inv (p : Inputs) (s : Store) : Prop := {inv}
def rank (p : Inputs) (s : Store) : Int := {rank}
def initial (p : Inputs) := {self.store(self.entry)}
def post (p : Inputs) (x : Int) : Prop := ({feasible}) ∧ (∀ y : Int, ({self.post("y")[0]}) → {optimal})
def body (p : Inputs) (s : Store) : Tree Store := {tree}
"""
        target = (f"(p : Inputs) (hi : {self.assumptions}) : Within (body p) (inv p) (rank p) "
                  "(post p) ((rank p (initial p)).toNat + 1) (initial p)")
        proof = (f"total (body p) (inv p) (rank p) (post p) (initial p) {init} "
                 f"(fun s hi => {natural}) (fun s hi => {paths})")
        return self.header,self.nodes,defs,target,proof
