"""Generate conditional integer path lemmas over a typed revision.

Calls assume the declared postcondition, never a cached proof of the callee.
Each loop is cut at its invariant. The results are local implications, not a
path coverage theorem or a proof of the interpreter.
"""
from copy import deepcopy
from dataclasses import dataclass

from core.math import Diagnostic, Vector
from formal.loops import _and, _require
from core.program.lower import SEARCH_OPS
from formal import frontier


@dataclass(frozen=True)
class Array:
    length: str
    function: str
    binder: str = None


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
        self.products = {}
        self.loops = ()
        self.heads = {}
        self.proc_rank = None
        self.region = {}
        self.focused = False

    def fresh(self, kind, size=None):
        base = kind.element if isinstance(kind, Vector) else kind
        _require(base in ("Int", "Nat"), "/layout", "integer slot", str(base))
        name = "v"+str(len(self.variables))
        if isinstance(kind, Vector):
            size = size or (integer(kind.size) if type(kind.size) is int else self.env.get(kind.size))
            _require(isinstance(size, str), "/layout", "known vector extent", str(kind))
            self.variables.append(f"({name} : Int → {base})")
            reader = name if base == "Int" else f"(fun i => (({name} i) : Int))"
            return Array(size, reader, name)
        self.variables.append(f"({name} : Int)")
        if kind == "Nat":
            self.assumptions.append("0 ≤ "+name)
        return name

    def expr(self, t, env=None, bound=(), total=False):
        env = self.env if env is None else env
        op = t.op
        if op == "literal":
            _require(type(t.value) in (bool, int), t.path, "integer or Bool", t.kind)
            return str(t.value) if type(t.value) is bool else integer(t.value)
        if op == "global":
            _require(t.value in env, t.path, "bound slot", t.value)
            if self.region and t.value in (self.region["first"],self.region["last"]):
                self.checks.append(f"0 < {self.env[self.region['free']]}")
            return env[t.value]
        if op == "local":
            _require(0 <= t.value < len(bound), t.path, "bound sum index", t.value)
            return bound[t.value][0]
        if op in ("sum", "maximum"):
            _require(t.kind in ("Int", "Nat"), t.path, "integer aggregation", t.kind)
            size = self.expr(t.args[0], env, bound, total)
            binder = f"idx{len(bound)}"
            idx = f"({binder} : Int)"
            start = len(self.checks)
            body = self.expr(t.args[1], env, ((idx, size), *bound), total)
            # An empty range skips its body. Guard every nested access by all
            # enclosing ranges, including when an inner extent uses an outer index.
            for i in range(start, len(self.checks)):
                self.checks[i] = f"(∀ {binder} : Nat, {idx} < {size} → {self.checks[i]})"
            if op == "sum":
                value = f"(((List.range (Int.toNat {size})).map (fun {binder} : Nat => {body})).sum)"
            else:
                start = len(self.checks)
                empty = self.expr(t.args[2], env, bound, total)
                for i in range(start, len(self.checks)):
                    self.checks[i] = f"({size} = 0 → {self.checks[i]})"
                value = f"(ORProof.LocalRange.maximum {size} (fun {binder} : Nat => {body}) {empty})"
            _require(len(value) <= 8192, t.path, "bounded term", len(value))
            return value
        symbols = {"+":"+", "-":"-", "*":"*", "==":"=", "<":"<", "<=":"≤", "and":"∧", "or":"∨"}
        _require(op in symbols or op in ("min","max","at"), t.path, "integer path expression", op)
        a = self.expr(t.args[0], env, bound, total)
        start = len(self.checks)
        b = self.expr(t.args[1], env, bound, total)
        if op in ("and", "or"):
            reached = a if op == "and" else "¬ "+a
            for i in range(start, len(self.checks)):
                self.checks[i] = f"({reached} → {self.checks[i]})"
        if op == "at":
            # Entry assumptions and invariants must be total. An unmodified
            # binder of exactly the vector's extent is in bounds by construction.
            if not (total and t.args[1].op == "local" and (b, a.length) in bound):
                self.checks.append(bounds(b, a.length))
            value = f"({a.function} {b})"
        elif op in ("min","max"):
            value = f"({op} {a} {b})"
        else:
            value = f"({a} {symbols[op]} {b})"
        _require(len(value) <= 8192, t.path, "bounded term", len(value))
        if op == "*" and not bound:
            self.products[value] = (a, b)
        return value

    def strides(self, checks):
        # Matching printed subterms is only a hint. Lean must prove all side
        # conditions before these inequalities can participate in a proof.
        hints = set()
        for check in checks:
            by_width = {}
            for term, (row, width) in self.products.items():
                if term not in check:
                    continue
                earlier = by_width.setdefault(width, [])
                for other in earlier:
                    hints.update(((other, row, width), (row, other, width)))
                    if len(hints) >= 8:
                        return sorted(hints)
                earlier.append(row)
        return sorted(hints)


class Generator:
    def __init__(self, current, graph):
        self.model = current.instance.problem
        self.program = current.revision.program
        self.graph = graph
        self.all_actions = current.analysis.contract.actions == "all"
        self.procs = {p.name:p for p in self.program.procedures}
        self.nodes = []
        self.bounded = current.analysis.contract.stop == 'bounded'
        self.region_rules = []
        self.contexts = {}
        self.range_hints = {}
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
        prefix = " ".join([*ctx.variables, *assumptions])
        conclusion = _and([f"({c})" for c in checks])
        statement = f"{prefix} : {conclusion}"
        if len(self.nodes) >= 512 or len(statement) > 32000:
            raise Diagnostic("E_BUDGET", b.path, "512 local goals, 32000 characters each", "exceeded")
        keys = {name: self.graph["interfaces"][name[1:]] if name.startswith(":")
                else self.graph["sites"][name]["key"] for name in sorted(ctx.uses)}
        kinds = self.links[b.path]
        target = parent or rule
        _require(target in kinds, b.path, "linked program obligation", target)
        hints = ctx.strides(checks)
        self.nodes.append(dict(site=b.path+"#"+rule+"@"+".".join(ctx.route), procedure=self.proc.name,
                               path=b.path, kind=rule, route=list(ctx.route), obligation=kinds[target],
                               uses=keys, proposition=statement, strides=[list(hint) for hint in hints]))

        self.contexts[self.nodes[-1]["site"]] = (ctx.heads.copy(), prefix, conclusion)

        if "ORProof.LocalRange." in statement or (rule == "progress_or_fallback" and "∃" in conclusion):
            # Specialization hints affect proof search only. Every candidate
            # bound, witness and index must typecheck against the actual goal.
            self.range_hints[self.nodes[-1]["site"]] = dict(
                limits=[f"h{i}" for i,t in enumerate(ctx.assumptions)
                        if t.startswith("((ORProof.LocalRange.maximum ")],
                witnesses=[f"h{i}" for i,t in enumerate(ctx.assumptions)
                           if "< (ORProof.LocalRange.maximum " in t],
                indices=[f"v{i}" for i,v in enumerate(ctx.variables) if v.endswith(" : Nat)")],
                selector=rule == "selector_membership" and "ORProof.LocalRange.First " in conclusion)

    def generate(self):
        for p in self.program.procedures:
            self.proc = p
            self.layout = {slot:kind for slot,kind,_ in p.layout}
            ctx = Context()
            ctx.uses.add(":"+p.name)
            for x in self.model.params:
                ctx.env[x.name] = ctx.fresh(x.kind)
            ctx.assumptions.extend(ctx.expr(t, total=True) for t in self.model.assumptions)
            self.inputs = ctx.env.copy()
            for slot, kind in p.params:
                ctx.env[slot] = ctx.fresh(kind)
            ctx.assumptions.extend(ctx.expr(t) for t in p.requires)
            if p.decreases is not None:
                ctx.proc_rank = ctx.expr(p.decreases)
            _require(not ctx.checks, "/requires", "total entry assumptions and rank", "partial indexing")
            self.walk(p.entry, ctx)
        return self.nodes

    def element_limits(self, ctx, invariants):
        # Propose a pointwise bound for an array sum from its literal writes.
        # It must hold at entry and on every back edge.
        slots = set()
        for term in invariants:
            if term.op != "<=" or term.args[0].op != "sum":
                continue
            body = term.args[0].args[1]
            if body.op == "at" and body.args[0].op == "global" and body.args[1].op == "local":
                slots.add(body.args[0].value)
        limits = []
        for slot in sorted(slots):
            writes = []
            for block in self.proc.blocks:
                if block.op == "state" and block.args[0] == slot:
                    writes.append(block.args[1])
                if block.op == "update":
                    writes.extend(value for name, _, value in block.args if name == slot)
            if not writes or any(t.op != "literal" or type(t.value) is not int for t in writes):
                continue
            limit = integer(max(t.value for t in writes))
            a = ctx.env[slot]
            limits.append(f"((ORProof.LocalRange.maximum {a.length} (fun i : Nat => "
                          f"{a.function} (i : Int)) {limit}) ≤ {limit})")
        return limits

    def loop(self, pc, b, ctx):
        guard, inv, rank = b.args
        if ctx.loops and pc == ctx.loops[-1][0]:
            _, old = ctx.loops[-1]
            self.emit(ctx, b, "preserve", [ctx.expr(t) for t in inv] + self.element_limits(ctx, inv))
            self.emit(ctx, b, "rank_decrease", [f"{ctx.expr(rank)} < {old}"])
            return
        _require(all(pc != header for header, _ in ctx.loops), b.path, "structured back edge", pc)
        self.emit(ctx, b, "init", [ctx.expr(t) for t in inv] + self.element_limits(ctx, inv))
        # Old assumptions and outer ranks mention immutable entry symbols.
        # Rebind precisely the live slots that this loop can overwrite.
        head = deepcopy(ctx)
        frame = b.path+"#frame"
        head.uses.add(frame)
        for slot in self.graph["sites"][frame]["writes"]:
            if slot in head.env and slot not in head.region.values():
                old_value = head.env[slot]
                size = old_value.length if isinstance(old_value, Array) else None
                head.env[slot] = head.fresh(self.layout[slot], size)
        if head.region:
            frontier.cut(head)
            frontier.tick(head)
        # Bind a semantic cut to entry symbols before the first body update.
        head.heads[pc] = head.env.copy()
        conditions = [head.expr(t, total=True) for t in inv] + self.element_limits(head, inv)
        _require(not head.checks, b.path, "total invariant", "partial indexing")
        head.assumptions.extend(conditions)
        old, cond = head.expr(rank), head.expr(guard)
        self.emit(head, b, "guard")
        self.emit(head, b, "rank_nonnegative", [f"0 ≤ {old}"])
        body = deepcopy(head)
        body.loops = (*head.loops, (pc, old))
        self.branch(body, b.next, cond, f"{pc}T")
        self.branch(head, b.alternate, "¬ "+cond, f"{pc}F")

    def branch(self, ctx, target, condition, label):
        ctx.assumptions.append(condition)
        ctx.route.append(label)
        self.walk(target, ctx)

    def choose(self, pc, b, ctx):
        slot, size, guard, score, fallback = b.args
        if size.op != "literal" or not 1 <= size.value <= 4:
            return self.symbolic_choice(pc, b, ctx)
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

    def symbolic_choice(self, pc, b, ctx):
        slot, size, guard, score, fallback = b.args
        extent = ctx.expr(size)
        self.emit(ctx, b, "extent_domain", parent="guard_domain")
        # A fresh natural represents an arbitrary action in the current range.
        candidate = deepcopy(ctx)
        name = "v"+str(len(ctx.variables))
        value = f"({name} : Int)"
        candidate.variables.append(f"({name} : Nat)")
        candidate.assumptions.append(f"{value} < {extent}")
        candidate.env[slot] = value
        allowed = candidate.expr(guard)
        self.emit(candidate, b, "guard_domain")
        progress = f"(∃ {name} : Nat, {value} < {extent} ∧ {allowed})"
        if not fallback:
            self.emit(ctx, b, "progress_or_fallback", [progress])

        candidate.assumptions.append(allowed)
        priced = deepcopy(candidate)
        priced.uses.add(b.path+"#score")
        cost = priced.expr(score)
        self.emit(priced, b, "score_domain")
        selector = deepcopy(ctx)
        selector.uses.add(b.path+"#score")
        first = (f"ORProof.LocalRange.First {extent} (fun {name} : Nat => {allowed}) "
                 f"(fun {name} : Nat => {cost})")
        self.emit(selector, b, "selector_membership", [f"{progress} → ∃ i, {first} i"])
        if not self.all_actions:
            candidate = priced
            candidate.assumptions.append(f"{first} {name}")
        candidate.route.append(f"{pc}A")
        self.walk(b.next, candidate)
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
            frontier.tick(ctx)
            if op in SEARCH_OPS:
                frontier.search(self, b, ctx)
                if op in ("finish","suspend"):
                    return
                pc = b.next
                continue
            if op == "while":
                return self.loop(pc, b, ctx)
            if op == "choose":
                return self.choose(pc, b, ctx)
            if op == "if":
                cond = ctx.expr(b.args[0])
                self.emit(ctx, b, "guard")
                self.branch(deepcopy(ctx), b.next, cond, f"{pc}T")
                return self.branch(ctx, b.alternate, "¬ "+cond, f"{pc}F")
            if op == "phase":
                # Meter transitions have no value-level effect. Their cost and
                # coverage remain open, as do all nonlocal program obligations.
                pass
            elif op in ("state", "let"):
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
                self.emit(ctx, b, "assertion_domain", parent="assertion")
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
