"""Typed, source-independent control flow shared by both program dialects."""
from dataclasses import dataclass, replace

from core.math import Diagnostic, NUMERIC, SCALARS, Term, Vector, elaborate, fields, identity
from core.analysis.spec import PHASES

SCHEMA = "orproof.program.v1"
SEARCH_OPS = ("frontier", "focus", "split", "visit", "prune", "exclude", "finish", "suspend")
FRONTIER_FIELDS = (("", "Nat"), ("rank", "Nat"), ("bounded", "Bool"), ("left", "Nat"),
                   ("closed", "Bool"), ("found", "Bool"), ("free", "Nat"), ("first", "Nat"),
                   ("last", "Nat"), ("empty", "Bool"), ("prunable", "Bool"))


def _name(value, path):
    if type(value) is not str or not value.isidentifier() or value == "result":
        raise Diagnostic("E_NAME", path, "identifier other than result", value)
    return value


def _list(value, path, length=None):
    if type(value) is not list or length is not None and len(value) != length:
        raise Diagnostic("E_ARITY", path, "list" if length is None else length, value)
    return value


def _scalar(kind, path):
    if kind not in SCALARS:
        raise Diagnostic("E_TYPE", path, list(SCALARS), str(kind))
    return kind


def _key(obj):
    if isinstance(obj, Term):
        return obj.key()
    if isinstance(obj, Vector):
        return ["Vec", obj.size, obj.element]
    if isinstance(obj, tuple):
        return [_key(x) for x in obj]
    return obj


@dataclass(frozen=True)
class Block:
    op: str
    args: tuple
    next: int
    alternate: int
    path: str

    def key(self):
        return [self.op, _key(self.args), self.next, self.alternate]


@dataclass(frozen=True)
class Procedure:
    name: str
    params: tuple
    result: object
    requires: tuple
    ensures: tuple
    decreases: object
    layout: tuple
    blocks: tuple
    entry: int

    def key(self):
        return [self.name, _key(self.params), self.result, _key(self.requires), _key(self.ensures),
                _key(self.decreases), _key(self.layout), [b.key() for b in self.blocks], self.entry]


@dataclass(frozen=True)
class Program:
    problem: str
    procedures: tuple

    @property
    def id(self):
        return identity(SCHEMA, [self.problem, [p.key() for p in self.procedures]])

    @property
    def selector(self):
        return identity("stable-min.v1", [self.id, "ascending_range"])

    def bind(self, task):
        if self.problem != task.contract.problem.id:
            raise Diagnostic("E_SUBJECT", "/program", task.contract.problem.id, self.problem)
        return task.bind_subject(self.id, self.selector if task.contract.actions == "fixed" else None)

    def read_sets(self):
        """Conservative input dependencies, including all contracts and recursive callees."""
        def inputs(obj):
            if isinstance(obj, Term):
                if obj.op == "global" and not obj.value.startswith("@") and obj.value != "result":
                    yield obj.value
                yield from inputs(obj.args)
            elif isinstance(obj, tuple):
                for item in obj:
                    yield from inputs(item)

        direct, calls = {}, {}
        for proc in self.procedures:
            args = tuple(b.args for b in proc.blocks)
            direct[proc.name] = set(inputs((proc.requires, proc.ensures, proc.decreases, args)))
            calls[proc.name] = {b.args[1] for b in proc.blocks if b.op == "call"}
        total = {name: names.copy() for name, names in direct.items()}
        changed = True
        while changed:
            changed = False
            for name, targets in calls.items():
                for target in targets:
                    if not total[target] <= total[name]:
                        total[name].update(total[target])
                        changed = True
        return {name: dict(direct=sorted(direct[name]), transitive=sorted(total[name])) for name in total}

    def obligations(self, task):
        subject = self.bind(task)
        goals = subject.goals()
        rules = {
            "while": ("init", "guard", "preserve", "rank_nonnegative", "rank_decrease", "loop_exit"),
            "choose": ("guard_domain", "progress_or_fallback", "score_domain", "selector_membership",
                       "allowed_successors" if task.contract.actions == "all" else "selected_successor"),
            "if": ("guard", "branches"), "update": ("definedness", "disjoint_writes"),
            "call": ("arguments", "precondition", "frame", "postcondition", "termination"),
            "commit": ("observation_prefix", "decision_domain", "irrevocable_output"),
            "query": ("oracle_signature", "oracle_permissions", "answer_validation", "oracle_charge"),
            "memo": ("cache_origin", "cache_key", "oracle_permissions", "answer_validation", "oracle_charge"),
            "return": ("definedness", "exit_contract"), "assert": ("assertion",),
            "frontier": ("root_coverage", "information", "rank_nonnegative"),
            "focus": ("live_region",), "split": ("child_coverage", "rank_decrease"),
            "visit": ("singleton", "feasibility", "valuation", "incumbent_monotone"),
            "prune": ("region_bound", "incumbent_witness", "no_improvement"),
            "exclude": ("region_empty",), "finish": ("global_closure", "exit_contract"),
            "suspend": ("frontier_coverage", "root_bounds", "exit_contract"),
            "hole": ("fill",),
        }
        for p in self.procedures:
            for pc, b in enumerate(p.blocks):
                for rule in rules.get(b.op, ("definedness",)):
                    goal = dict(id=identity("block-goal.v1", [subject.id, p.name, pc, rule]),
                                kind=rule, procedure=p.name, block=pc, path=b.path, status="open")
                    if b.op == "hole":
                        goal.update(status="blocked", hole=b.args[0], visible=_key(b.args[1]),
                                    computation=task.computation.id)
                    goals.append(goal)
        return goals

    def access_sites(self, task):
        """Potential reads only. Branch reachability and dynamic indices still need checking."""
        from .oracles import capability
        policy = {o.field: o for o in task.computation.observations}

        def references(node):
            if isinstance(node, Term):
                if node.op == "at":
                    yield node.args[0], node.args[1]
                    yield from references(node.args[1])
                elif node.op == "global":
                    yield node, None
                else:
                    yield from references(node.args)
            elif isinstance(node, tuple):
                for item in node:
                    yield from references(item)

        sites = []
        for proc in self.procedures:
            bodies = [("requires", proc.requires), ("ensures", proc.ensures), ("decreases", proc.decreases)]
            bodies.extend((b.op, b.args) for b in proc.blocks)
            for op, body in bodies:
                for term, position in references(body):
                    rule = policy.get(term.value)
                    if rule is None:
                        continue
                    status = "start"
                    if rule.when == "hidden" or rule.when == "arrival" and position is None:
                        status = "forbidden_if_reached"
                    elif rule.when == "arrival":
                        status = "prefix_check"
                    sites.append(dict(procedure=proc.name, op=op, path=term.path,
                                      field=term.value, position=_key(position), access=status))
            for b in proc.blocks:
                if b.op in ("query", "memo"):
                    item = dict(procedure=proc.name, op=b.op, path=b.path, oracle=b.args[1])
                    try:
                        oracle = capability(task.computation, b.args[1], b.path)
                        item.update(access="check_dependencies", allowed=list(oracle.readable_inputs),
                                    charges=dict(oracle.charges))
                    except Diagnostic as exc:
                        item.update(access="blocked_if_reached", diagnostic=exc.record())
                    sites.append(item)
        return sites


class _Compiler:
    def __init__(self, problem, signatures):
        self.problem, self.signatures = problem, signatures
        if any(d.name == "result" for d in problem.params):
            raise Diagnostic("E_NAME", "/params/result", "reserved procedure result name", "result")
        self.layout, self.blocks = [], []
        self.frontier = None
        self.env = {p.name: (p.name, p.kind, False) for p in problem.params}

    def bind(self, env, name, kind, path, mutable=False):
        _name(name, path)
        if name in env:
            raise Diagnostic("E_DUPLICATE", path, "fresh local", name)
        slot = f"@{len(self.layout)}"
        env[name] = (slot, kind, mutable)
        self.layout.append((slot, kind, mutable))
        return slot

    def procedure(self, spec, path):
        params = []
        for name, kind in spec.get("params", []):
            params.append((self.bind(self.env, name, kind, path), kind))
        self.result = spec.get("result")
        req = tuple(self.term(x, self.env, f"{path}/requires/{i}", "Bool")
                    for i, x in enumerate(_list(spec.get("requires", []), path + "/requires")))
        post = dict(self.env, result=("result", self.result, False))
        ens = tuple(self.term(x, post, f"{path}/ensures/{i}", "Bool")
                    for i, x in enumerate(_list(spec.get("ensures", []), path + "/ensures")))
        rank = spec.get("decreases")
        if rank is not None:
            rank = self.term(rank, self.env, path + "/decreases", "Int")
        entry, pending = self.sequence(spec["body"], self.env, path + "/body")
        if pending or entry == -1:
            raise Diagnostic("E_EXIT", path + "/body", "return on every path", "fallthrough")
        return Procedure(spec["name"], tuple(params), self.result, req, ens, rank, tuple(self.layout),
                         tuple(self.blocks), entry)

    @staticmethod
    def term(raw, env, path, kind=None):
        t = elaborate(raw, {name: item[1] for name, item in env.items()}, path)
        if kind is not None and t.kind != kind:
            if not (t.kind in NUMERIC and kind in NUMERIC and NUMERIC.index(t.kind) < NUMERIC.index(kind)):
                raise Diagnostic("E_TYPE", path, str(kind), str(t.kind))

        def slots(node):
            if node.op == "global":
                return replace(node, value=env[node.value][0])
            return replace(node, args=tuple(slots(a) for a in node.args))

        return slots(t)

    def link(self, edges, pc):
        for prev, field in edges:
            self.blocks[prev] = replace(self.blocks[prev], **{field: pc})

    def sequence(self, body, env, path):
        entry, pending = -1, []
        env = env.copy()
        for i, stmt in enumerate(_list(body, path)):
            loc = f"{path}/{i}"
            pc = len(self.blocks)
            if entry == -1:
                entry = pc
            elif not pending:
                raise Diagnostic("E_UNREACHABLE", loc, "reachable statement", "after exit")
            self.link(pending, pc)
            self.blocks.append(None)
            pending = self.statement(stmt, env, loc, pc)
        return entry, pending

    def branch(self, code, env, path, pc, field):
        start, pending = self.sequence(code, env, path)
        if start == -1:
            return [(pc, field)]
        self.link([(pc, field)], start)
        return pending

    def statement(self, stmt, env, loc, pc):
        if type(stmt) is list and stmt and stmt[0] in SEARCH_OPS:
            return self.search_statement(stmt, env, loc, pc)
        sizes = {"state": 3, "let": 3, "update": 2, "if": 4, "while": 5, "call": 4,
                 "choose": 6, "assert": 2, "return": 2, "hole": 2, "phase": 2,
                 "commit": 4, "query": 4, "memo": 4}
        if not _list(stmt, loc) or type(stmt[0]) is not str or stmt[0] not in sizes:
            raise Diagnostic("E_STATEMENT", loc, list(sizes), stmt)
        op = stmt[0]
        _list(stmt, loc, sizes[op])

        def term(i, kind=None):
            return self.term(stmt[i], env, f"{loc}/{i}", kind)

        def writable(name, path):
            _name(name, path)
            if name not in env or not env[name][2]:
                raise Diagnostic("E_WRITE", path, "mutable state", name)
            return env[name][:2]

        if op == "commit":
            decision = next((d for d in self.problem.decisions if d.name == stmt[1]), None)
            if self.result is not None or decision is None or not isinstance(decision.kind, Vector):
                raise Diagnostic("E_COMMIT", loc, "vector decision in main algorithm", stmt[1])
            args = (decision.name, term(2, "Int"), term(3, decision.kind.element))
        elif op in ("query", "memo"):
            oracle = _name(stmt[2], loc)
            terms = tuple(self.term(x, env, f"{loc}/3/{i}", "Rat")
                          for i, x in enumerate(_list(stmt[3], loc + "/3")))
            if not terms:
                raise Diagnostic("E_ARITY", loc, "nonempty score list", 0)
            args = (self.bind(env, stmt[1], "Nat", loc), oracle, terms)
        elif op == "phase":
            if self.result is not None or stmt[1] not in PHASES:
                raise Diagnostic("E_PHASE", loc, "main algorithm phase", stmt[1])
            args = (stmt[1],)
        elif op in ("state", "let"):
            init = stmt[2]
            if type(init) is list and init[:1] == ["fill"]:
                _list(init, loc + "/2", 3)
                # Allocation shapes can depend on immutable problem inputs only.
                inputs = {k: item for k, item in self.env.items() if not item[0].startswith("@")}
                size = self.term(init[1], inputs, loc + "/2/1", "Nat")
                extent = size.value if size.op in ("literal", "global") else "expr:" + size.id
                value = self.term(init[2], env, loc + "/2/2")
                kind = Vector(extent, _scalar(value.kind, value.path))
            else:
                size, value = None, term(2)
                kind = value.kind
            slot = self.bind(env, stmt[1], kind, loc, op == "state")
            args = (slot, value, size)
        elif op == "update":
            writes = []
            for j, pair in enumerate(_list(stmt[1], loc + "/1")):
                path = f"{loc}/1/{j}"
                lhs, rhs = _list(pair, path, 2)
                index = None
                if type(lhs) is list:
                    tag, name, raw = _list(lhs, path + "/0", 3)
                    slot, kind = writable(name, path)
                    if tag != "at" or not isinstance(kind, Vector):
                        raise Diagnostic("E_TYPE", path, "indexed vector", lhs)
                    index = self.term(raw, env, path + "/0/2", "Int")
                    kind = kind.element
                else:
                    slot, kind = writable(lhs, path)
                for previous, other, _ in writes:
                    if slot == previous and (index is None or other is None or index.key() == other.key()):
                        raise Diagnostic("E_ALIAS", path, "disjoint locations", lhs)
                writes.append((slot, index, self.term(rhs, env, path + "/1", kind)))
            if not writes:
                raise Diagnostic("E_ARITY", loc, "nonempty update", 0)
            args = tuple(writes)
        elif op in ("if", "assert"):
            args = (term(1, "Bool"),)
        elif op == "while":
            inv = tuple(self.term(x, env, f"{loc}/2/{i}", "Bool")
                        for i, x in enumerate(_list(stmt[2], loc + "/2")))
            if not inv:
                raise Diagnostic("E_INVARIANT", loc, "loop invariant", [])
            args = (term(1, "Bool"), inv, term(3, "Int"))
        elif op == "choose":
            slot, kind = writable(stmt[1], loc)
            if kind != "Nat":
                raise Diagnostic("E_TYPE", loc, "Nat choice slot", str(kind))
            args = (slot, term(2, "Nat"), term(3, "Bool"), term(4, "Rat"), stmt[5] is not None)
        elif op == "call":
            target = _name(stmt[2], loc)
            if target not in self.signatures:
                raise Diagnostic("E_UNBOUND", loc, "procedure", target)
            params, result = self.signatures[target]
            actual = _list(stmt[3], loc + "/3", len(params))
            terms = tuple(self.term(x, env, f"{loc}/3/{i}", kind)
                          for i, (x, kind) in enumerate(zip(actual, params)))
            args = (self.bind(env, stmt[1], result, loc), target, terms)
        elif op == "hole":
            args = (_name(stmt[1], loc), tuple(env.values()))
        elif self.result is not None:
            args = (term(1, self.result),)
        else:
            if self.frontier is not None:
                raise Diagnostic("E_EXIT", loc, "finish or suspend the live frontier", "return")
            fields(stmt[1], loc + "/1", (d.name for d in self.problem.decisions))
            args = tuple((d.name, self.term(stmt[1][d.name], env, loc + "/1/" + d.name, d.kind))
                         for d in self.problem.decisions)
        self.blocks[pc] = Block(op, args, -1, -1, loc)
        if op == "return":
            return []
        if op == "if":
            return (self.branch(stmt[2], env, loc + "/2", pc, "next") +
                    self.branch(stmt[3], env, loc + "/3", pc, "alternate"))
        if op == "while":
            self.link(self.branch(stmt[4], env, loc + "/4", pc, "next"), pc)
            return [(pc, "alternate")]
        pending = [(pc, "next")]
        if op == "choose" and stmt[5] is not None:
            pending += self.branch(stmt[5], env, loc + "/5", pc, "alternate")
        return pending

    def search_statement(self, stmt, env, loc, pc):
        op = stmt[0]
        _list(stmt, loc, {"focus": 3, "split": 4}.get(op, 2))
        name = _name(stmt[1], loc)
        if op == "frontier":
            if loc != "/body/0":
                raise Diagnostic("E_FRONTIER", loc, "first statement of main algorithm", loc)
            self.frontier = name
            slots = tuple((key, self.bind(env, name + "_" + key if key else name, kind, loc))
                          for key, kind in FRONTIER_FIELDS)
            # Interval reasoning consumes a full snapshot, including objective and constraint data.
            reads = tuple(self.term(p.name, env, loc) for p in self.problem.params)
            args = (slots, reads)
        elif name != self.frontier:
            raise Diagnostic("E_FRONTIER", loc, "declared frontier", name)
        elif op == "focus":
            args = (self.term(stmt[2], env, loc + "/2", "Int"),)
        elif op == "split":
            values = None if stmt[3] is None else tuple(
                self.term(v, env, f"{loc}/3/{i}", "Int") for i, v in enumerate(_list(stmt[3], loc + "/3")))
            args = (self.term(stmt[2], env, loc + "/2", "Int"), values)
        else:
            args = ()
        self.blocks[pc] = Block(op, args, -1, -1, loc)
        return [] if op in ("finish", "suspend") else [(pc, "next")]


def lower(problem, spec):
    fields(spec, "", ("schema", "name", "implements", "procedures", "body"))
    if spec["schema"] != SCHEMA:
        raise Diagnostic("E_SCHEMA", "/schema", SCHEMA, spec["schema"])
    if spec["implements"] != "host":
        raise Diagnostic("E_SUBJECT", "/implements", "host", spec["implements"])
    main = _name(spec["name"], "/name")
    signatures = {}
    for i, p in enumerate(_list(spec["procedures"], "/procedures")):
        path = f"/procedures/{i}"
        fields(p, path, ("name", "params", "result", "requires", "ensures", "decreases", "body"))
        name = _name(p["name"], path)
        if name in signatures or name == main:
            raise Diagnostic("E_DUPLICATE", path, "fresh procedure", name)
        kinds = tuple(_scalar(_list(x, path, 2)[1], path) for x in _list(p["params"], path))
        signatures[name] = (kinds, _scalar(p["result"], path))
    procedures = [_Compiler(problem, signatures).procedure(spec, "")]
    procedures.extend(_Compiler(problem, signatures).procedure(p, f"/procedures/{i}")
                      for i, p in enumerate(spec["procedures"]))
    calls = {p.name: {b.args[1] for b in p.blocks if b.op == "call"} for p in procedures}
    reach = {}
    for p in procedures:
        seen, todo = set(), list(calls[p.name])
        while todo:
            name = todo.pop()
            if name == p.name and p.decreases is None:
                raise Diagnostic("E_RANK", "/procedures", "rank for recursive calls", name)
            if name not in seen:
                seen.add(name)
                todo.extend(calls[name])
        reach[p.name] = seen
    # Mark edges inside a recursive component. Its members share a single Nat order.
    for i, p in enumerate(procedures):
        blocks = tuple(replace(b, args=(*b.args, p.name in reach[b.args[1]]))
                       if b.op == "call" else b for b in p.blocks)
        procedures[i] = replace(p, blocks=blocks)
    return Program(problem.id, tuple(procedures))
