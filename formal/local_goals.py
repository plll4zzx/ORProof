"""Generate conditional integer path lemmas over a typed revision.

Calls assume the declared postcondition, never a cached proof of the callee.
Each loop is cut at its invariant. The results are local implications, not a
path coverage theorem or a proof of the interpreter.
"""
from copy import deepcopy
from dataclasses import dataclass

from core.math import Diagnostic, Vector
from formal.loops import _and, _require


@dataclass(frozen=True)
class Array:
    length: str
    function: str


def integer(n):
    return f"({n} : Int)"


def bounds(index, size):
    return f"(0 ≤ {index} ∧ {index} < {size})"


class Context:
    def __init__(self):
        self.env = {}
        self.variables = []
        self.assumptions = []
        self.route = []
        self.uses = set()
        self.checks = []
        self.loop = None
        self.proc_rank = None

    def fresh(self, kind, size=None):
        base = kind.element if isinstance(kind, Vector) else kind
        _require(base in ("Int", "Nat"), "/layout", "integer slot", str(base))
        name = "v"+str(len(self.variables))
        if isinstance(kind, Vector):
            size = size or (integer(kind.size) if type(kind.size) is int else self.env.get(kind.size))
            _require(isinstance(size, str), "/layout", "known vector extent", str(kind))
            self.variables.append(f"({name} : Int → {base})")
            reader = name if base == "Int" else f"(fun i => (({name} i) : Int))"
            return Array(size, reader)
        self.variables.append(f"({name} : Int)")
        if kind == "Nat":
            self.assumptions.append("0 ≤ "+name)
        return name

    def expr(self, t, env=None):
        env = self.env if env is None else env
        op = t.op
        if op == "literal":
            _require(type(t.value) in (bool, int), t.path, "integer or Bool", t.kind)
            return str(t.value) if type(t.value) is bool else integer(t.value)
        if op == "global":
            _require(t.value in env, t.path, "bound slot", t.value)
            return env[t.value]
        symbols = {"+":"+", "-":"-", "*":"*", "==":"=", "<":"<", "<=":"≤", "and":"∧", "or":"∨"}
        _require(op in symbols or op in ("min","max","at"), t.path, "integer path expression", op)
        if op == "*":
            _require(any(x.op == "literal" for x in t.args), t.path, "linear product", op)
        a, b = (self.expr(arg, env) for arg in t.args)
        if op == "at":
            self.checks.append(bounds(b, a.length))
            value = f"({a.function} {b})"
        elif op in ("min","max"):
            value = f"({op} {a} {b})"
        else:
            value = f"({a} {symbols[op]} {b})"
        _require(len(value) <= 8192, t.path, "bounded term", len(value))
        return value


class Generator:
    def __init__(self, current, graph):
        self.model = current.instance.problem
        self.program = current.revision.program
        self.graph = graph
        self.all_actions = current.analysis.contract.actions == "all"
        self.procs = {p.name:p for p in self.program.procedures}
        self.nodes = []
        self.visits = 0
        self.links = {}
        for g in self.program.obligations(current.analysis):
            if "path" in g:
                self.links.setdefault(g["path"], {})[g["kind"]] = g["id"]

    def emit(self, ctx, b, rule, conclusions=(), *, parent=None):
        checks = ctx.checks + list(conclusions)
        ctx.checks = []
        if not checks:
            return
        assumptions = [f"(h{i} : {v})" for i,v in enumerate(ctx.assumptions)]
        statement = " ".join([*ctx.variables,*assumptions,":",_and([f"({c})" for c in checks])])
        if len(self.nodes) >= 512 or len(statement) > 32000:
            raise Diagnostic("E_BUDGET", b.path, "512 local goals, 32000 characters each", "exceeded")
        keys = {name: self.graph["interfaces"][name[1:]] if name.startswith(":")
                else self.graph["sites"][name]["key"] for name in sorted(ctx.uses)}
        kinds = self.links[b.path]
        target = parent or rule
        _require(target in kinds, b.path, "linked program obligation", target)
        self.nodes.append(dict(site=b.path+"#"+rule+"@"+".".join(ctx.route), procedure=self.proc.name,
                               path=b.path, kind=rule, route=list(ctx.route), obligation=kinds[target],
                               uses=keys, proposition=statement))

    def generate(self):
        for p in self.program.procedures:
            self.proc = p
            self.layout = {slot:kind for slot,kind,_ in p.layout}
            _require(sum(b.op=="while" for b in p.blocks) <= 1, "/body", "one loop per procedure", "nested")
            ctx = Context()
            ctx.uses.add(":"+p.name)
            for x in self.model.params:
                ctx.env[x.name] = ctx.fresh(x.kind)
            ctx.assumptions.extend(ctx.expr(t) for t in self.model.assumptions)
            self.inputs = ctx.env.copy()
            for slot, kind in p.params:
                ctx.env[slot] = ctx.fresh(kind)
            ctx.assumptions.extend(ctx.expr(t) for t in p.requires)
            if p.decreases is not None:
                ctx.proc_rank = ctx.expr(p.decreases)
            _require(not ctx.checks, "/requires", "total entry assumptions and rank", "partial indexing")
            self.walk(p.entry, ctx)
        return self.nodes

    def loop(self, pc, b, ctx):
        guard, inv, rank = b.args
        if ctx.loop is not None:
            header, old = ctx.loop
            _require(pc == header, b.path, "same loop header", pc)
            self.emit(ctx, b, "preserve", [ctx.expr(t) for t in inv])
            self.emit(ctx, b, "rank_decrease", [f"{ctx.expr(rank)} < {old}"])
            return
        self.emit(ctx, b, "init", [ctx.expr(t) for t in inv])
        # Abstract all mutable values. No hypothesis about the first iteration
        # may be used as an induction hypothesis on a later visit.
        head = Context()
        head.uses = set(ctx.uses)
        head.route = list(ctx.route)
        for x in self.model.params:
            head.env[x.name] = head.fresh(x.kind)
        head.assumptions.extend(head.expr(t) for t in self.model.assumptions)
        for slot, kind, _ in self.proc.layout:
            if slot in ctx.env:
                head.env[slot] = head.fresh(kind)
        head.assumptions.extend(head.expr(t) for t in self.proc.requires)
        if self.proc.decreases is not None:
            head.proc_rank = head.expr(self.proc.decreases)
        conditions = [head.expr(t) for t in inv]
        _require(not head.checks, b.path, "total invariant", "partial indexing")
        head.assumptions.extend(conditions)
        old, cond = head.expr(rank), head.expr(guard)
        self.emit(head, b, "guard")
        self.emit(head, b, "rank_nonnegative", [f"0 ≤ {old}"])
        body = deepcopy(head)
        body.loop = (pc, old)
        self.branch(body, b.next, cond, f"{pc}T")
        self.branch(head, b.alternate, "¬ "+cond, f"{pc}F")

    def branch(self, ctx, target, condition, label):
        ctx.assumptions.append(condition)
        ctx.route.append(label)
        self.walk(target, ctx)

    def choose(self, pc, b, ctx):
        slot, size, guard, score, fallback = b.args
        _require(size.op=="literal" and 1 <= size.value <= 4, b.path, "1..4 constant choices", size.op)
        values = [integer(i) for i in range(size.value)]
        domains = [ctx.expr(guard, dict(ctx.env, **{slot:v})) for v in values]
        self.emit(ctx, b, "guard_domain")
        progress = "("+ " ∨ ".join(domains)+")"
        if not fallback:
            self.emit(ctx, b, "progress_or_fallback", [progress])
        selection = deepcopy(ctx)
        selection.uses.add(b.path+"#score")
        costs, checks = [], []
        for x, allowed in zip(values, domains):
            costs.append(selection.expr(score, dict(ctx.env, **{slot:x})))
            checks.extend(f"({allowed} → {c})" for c in selection.checks)
            selection.checks.clear()
        self.emit(selection, b, "score_domain", checks)
        # Earlier actions win ties. A guard edit affects the selector as well
        # as all successor contexts. Ranking never restricts an all-action goal.
        winners = []
        for i, cost in enumerate(costs):
            wins = [f"({domains[j]} → {cost} {'<' if j < i else '≤'} {other})"
                    for j,other in enumerate(costs) if i != j]
            winners.append("("+_and([domains[i], *wins])+")")
        self.emit(selection, b, "selector_membership", [progress+" → ("+" ∨ ".join(winners)+")"])
        for i, x in enumerate(values):
            child = deepcopy(ctx if self.all_actions else selection)
            child.env[slot] = x
            self.branch(child, b.next, domains[i] if self.all_actions else winners[i], f"{pc}A{i}")
        if fallback:
            self.branch(ctx, b.alternate, "¬ "+progress, f"{pc}N")

    def call(self, b, ctx):
        slot, name, terms, recursive = b.args
        callee = self.procs[name]
        ctx.uses.add(":"+name)
        args = [ctx.expr(t) for t in terms]
        self.emit(ctx, b, "arguments")
        env = {**self.inputs, **{k:v for (k,_),v in zip(callee.params,args)}}
        self.emit(ctx, b, "precondition", [ctx.expr(t, env) for t in callee.requires])
        if callee.decreases is not None:
            rank = ctx.expr(callee.decreases, env)
            condition = [f"0 ≤ {rank}"]
            if recursive:
                condition.append(f"{rank} < {ctx.proc_rank}")
            self.emit(ctx, b, "termination", condition)
        result = ctx.fresh(callee.result)
        ctx.env[slot] = env["result"] = result
        assumptions = [ctx.expr(t, env) for t in callee.ensures]
        _require(not ctx.checks, b.path, "total postcondition", "partial indexing")
        ctx.assumptions.extend(assumptions)

    def update(self, b, ctx):
        written, distinct, values = {}, [], {}
        for slot,index,expr in b.args:
            value = ctx.expr(expr)
            if index is None:
                values[slot] = value
                continue
            pos = ctx.expr(index)
            current = values.get(slot, ctx.env[slot])
            ctx.checks.append(bounds(pos, current.length))
            distinct.extend(f"{pos} ≠ {other}" for other in written.setdefault(slot, []))
            written[slot].append(pos)
            # Both indices and right hand sides refer to the pre-state.
            values[slot] = Array(current.length, f"(fun i => if i = {pos} then {value} else {current.function} i)")
        self.emit(ctx, b, "definedness")
        self.emit(ctx, b, "disjoint_writes", distinct)
        ctx.env.update(values)

    def walk(self, pc, ctx):
        while True:
            self.visits += 1
            if self.visits > 1024:
                raise Diagnostic("E_BUDGET", "/paths", "1024 symbolic visits", self.visits)
            b = self.proc.blocks[pc]
            ctx.uses.add(b.path+"#step")
            op = b.op
            if op == "while":
                return self.loop(pc, b, ctx)
            if op == "choose":
                return self.choose(pc, b, ctx)
            if op == "if":
                cond = ctx.expr(b.args[0])
                self.emit(ctx, b, "guard")
                self.branch(deepcopy(ctx), b.next, cond, f"{pc}T")
                return self.branch(ctx, b.alternate, "¬ "+cond, f"{pc}F")
            if op in ("state", "let"):
                slot, expr, size = b.args
                value = ctx.expr(expr)
                if size is not None:
                    value = Array(ctx.expr(size), f"(fun (_ : Int) => {value})")
                ctx.env[slot] = value
                self.emit(ctx, b, "definedness")
            elif op == "update":
                self.update(b, ctx)
            elif op == "assert":
                claim = ctx.expr(b.args[0])
                self.emit(ctx, b, "assertion", [claim])
                ctx.assumptions.append(claim)
            elif op == "call":
                self.call(b, ctx)
            elif op == "return":
                if self.proc.result is not None:
                    value = ctx.expr(b.args[0])
                    self.emit(ctx, b, "definedness")
                    env = dict(ctx.env, result=value)
                    self.emit(ctx, b, "exit_contract", [ctx.expr(t, env) for t in self.proc.ensures])
                else:
                    for _,t in b.args:
                        ctx.expr(t)
                    self.emit(ctx, b, "definedness")
                return
            else:
                _require(False, b.path, "local path instruction", op)
            pc = b.next
