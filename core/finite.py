"""Instance expansion of explicitly ordered finite sets and partial scalar maps."""
from collections import Counter

from core.math import (Diagnostic, NUMERIC, SCALARS, Vector, elaborate, fields,
                       identity, require_kind, scalar)
from core.math.terms import OPERATIONS
from core.problem import declare
from core.problem.definedness import obligations
from core.problem.domain import decision_domain
from core.wire import MODULE, limit

SCHEMA = "orproof.finite.v1"
DYNAMIC = "orproof.finite.v2"
REPORT_SCHEMA = "orproof.finite-expansion.v1"
FOLDS = {"forall": ("and", True), "exists": ("or", False),
         "sum_over": ("+", 0), "product_over": ("*", 1)}


def name(value, path):
    if type(value) is not str or not value.isidentifier():
        raise Diagnostic("E_NAME", path, "identifier", value)
    return value


def names(obj, path):
    if type(obj) is not dict:
        raise Diagnostic("E_TYPE", path, "declarations", type(obj).__name__)
    for key in obj:
        name(key, path+"/"+key)


def ordered(spec, path):
    fields(spec, path, ("keys", "order"))
    if spec["order"] not in ("ascending", "descending"):
        raise Diagnostic("E_ORDER", path+"/order", "ascending or descending", spec["order"])
    keys = spec["keys"]
    if type(keys) is not list:
        raise Diagnostic("E_TYPE", path+"/keys", "array", type(keys).__name__)
    seen = set()
    for i, key in enumerate(keys):
        loc = f"{path}/keys/{i}"
        scalar("Nat", key, loc)
        if key in seen:
            raise Diagnostic("E_DUPLICATE", loc, "distinct key", key)
        seen.add(key)
    return sorted(keys, reverse=spec["order"] == "descending")


def entries(raw, axis, path):
    if type(raw) is not list:
        raise Diagnostic("E_TYPE", path, "key-value pairs", type(raw).__name__)
    values = {}
    members = set(axis)
    for i, pair in enumerate(raw):
        loc = f"{path}/{i}"
        if type(pair) is not list or len(pair) != 2:
            raise Diagnostic("E_TYPE", loc, "key-value pair", pair)
        k, v = pair
        scalar("Nat", k, loc+"/0")
        if k not in members:
            raise Diagnostic("E_KEY", loc+"/0", "declared key", k)
        if k in values:
            raise Diagnostic("E_DUPLICATE", loc+"/0", "distinct key", k)
        values[k] = v
    return values


def combine(op, terms):
    """Preserve source order and logarithmic depth, including short circuits."""
    while len(terms) > 1:
        terms = [[op, terms[i], terms[i+1]] for i in range(0, len(terms)-1, 2)] + (
            terms[-1:] if len(terms) % 2 else [])
    return terms[0]


def dynamic_slot(key, table):
    """Capped minimum of i + n*abs(key-k). A miss yields the invalid index n."""
    n = len(table)
    if not n:
        # Even has(empty, key) must evaluate the key and its obligations.
        return ["min", 0, key]
    candidates = [["+", i, ["*", n, ["max", ["-", key, k], ["-", k, key]]]]
                  for k, i in table.items()]
    return ["min", n, combine("min", candidates)]


class Expansion:
    def __init__(self, axes, dynamic):
        self.dynamic = dynamic
        self.axes = axes
        self.symbols = {}
        self.layouts = {}
        self.offsets = {}
        self.reads = {}
        self.dynamic_keys = {}
        self.nodes = 0
        self.slots = 0

    def declaration(self, key, kind, path, data=None):
        if key in self.symbols or key in self.axes:
            raise Diagnostic("E_DUPLICATE", path, "fresh declaration", key)
        if kind in SCALARS:
            self.symbols[key] = kind
            return kind
        if (type(kind) is not list or len(kind) != 3 or kind[0] != "Map" or
                type(kind[1]) is not str or kind[1] not in self.axes or kind[2] not in SCALARS):
            raise Diagnostic("E_TYPE", path, "scalar or Map over declared set", kind)
        _, axis, elem = kind
        keys = self.axes[axis]
        self.slots += len(keys)
        limit(path, "map slots", 32768, self.slots)
        if data is not None:
            values = entries(data[key], keys, "/data/"+key)
            keys = [k for k in keys if k in values]
            data[key] = [values[k] for k in keys]
        self.layouts[key] = dict(axis=axis, keys=keys, role="decision" if data is None else "parameter")
        self.offsets[key] = {k: i for i, k in enumerate(keys)}
        self.symbols[key] = Vector(len(keys), elem)
        return ["Vec", len(keys), elem]

    def term(self, expr, path, scope=()):
        self.nodes += 1
        limit(path, "expansion steps", 32768, self.nodes)
        if type(expr) is str:
            for var, _, value in scope:
                if expr == var:
                    return value
            if expr in self.layouts:
                raise Diagnostic("E_TYPE", path, "scalar or explicit map read", expr)
            return expr
        if type(expr) is not list:
            return expr
        if not expr or type(expr[0]) is not str:
            raise Diagnostic("E_TERM", path, "operation", expr)
        op = expr[0]
        arity = 3 if op in FOLDS else 2
        if len(expr) != arity+1:
            raise Diagnostic("E_ARITY", path, arity, len(expr)-1)
        if op in FOLDS:
            var = name(expr[1], path+"/1")
            axis = name(expr[2], path+"/2")
            if axis not in self.axes:
                raise Diagnostic("E_UNBOUND", path+"/2", "declared set", axis)
            keys = self.axes[axis]
            binary, unit = FOLDS[op]
            def body(k):
                return self.term(expr[3], path+"/3", ((var, axis, k), *scope))
            if not keys:
                # Type-check the unexecuted body, without evaluating even a single lookup.
                probe = elaborate(body(0), self.symbols, path+"/3")
                require_kind(probe, ("Bool",) if type(unit) is bool else NUMERIC)
                if probe.kind == "Int":
                    return ["-", unit, 0]
                if probe.kind == "Rat":
                    return {"rat": [unit, 1]}
                return unit
            return combine(binary, [body(k) for k in keys]+[unit])
        if op in ("has", "get"):
            target = name(expr[1], path+"/1")
            if target not in self.offsets:
                raise Diagnostic("E_UNBOUND", path+"/1", "declared map", target)
            loc = path+"/2"
            if not self.dynamic and type(expr[2]) not in (int, str):
                raise Diagnostic("E_KEY", loc, "natural literal or finite binder", expr[2])
            key = self.term(expr[2], loc, scope)
            table = self.offsets[target]
            # Empty folds can lower to a literal, but their source is still a
            # computed key. Only literals and bound names occupy fixed slots.
            fixed = type(expr[2]) is int or (type(expr[2]) is str and
                                             any(expr[2] == v for v, _, _ in scope))
            if self.dynamic and not fixed:
                key_term = elaborate(key, self.symbols, loc)
                require_kind(key_term, ("Nat",))
                self.nodes += 6*len(table)+1
                limit(loc, "expansion steps", 32768, self.nodes)
                index = dynamic_slot(key, table)
                MODULE.check(index, loc)  # Bound repeated subtrees before walking them.
                if op == "has":
                    return ["<", index, len(table)]
                key = None
            else:
                scalar("Nat", key, loc)
                if op == "has":
                    return key in table
                index = table.get(key, len(table))
            read = ["at", target, index]
            if key is None:
                self.dynamic_keys[id(read)] = key_term
            self.reads[id(read)] = (read, dict(source=path, map=target, key=key,
                                               bindings=[list(s) for s in reversed(scope)]))
            return read
        if op not in OPERATIONS and op != "ceil_div":
            raise Diagnostic("E_OPERATOR", path+"/0", "finite scalar operation", op)
        return [op, self.term(expr[1], path+"/1", scope), self.term(expr[2], path+"/2", scope)]

    def origins(self, expr, path, keys):
        if type(expr) is list:
            if expr[0] == "at":
                yield from self.origins(expr[2], path+"/2", keys)
                if id(expr) in self.dynamic_keys:
                    keys[path+"/2"] = self.dynamic_keys[id(expr)]
                yield path+"/2", dict(self.reads[id(expr)][1])
            else:
                for i, arg in enumerate(expr[1:], 1):
                    yield from self.origins(arg, f"{path}/{i}", keys)


def lower(spec, data):
    return _lower(spec, data, {})


def _lower(spec, data, keys):
    """Preserve input declarations, while assigning each present key a unique slot."""
    MODULE.check(spec, "/source")
    MODULE.check(data, "/data")
    fields(spec, "", ("schema", "sets", "params", "decisions", "assumptions", "constraints",
                      "objective", "direction"))
    if spec["schema"] not in (SCHEMA, DYNAMIC):
        raise Diagnostic("E_SCHEMA", "/schema", [SCHEMA, DYNAMIC], spec["schema"])
    for kind in ("sets", "params", "decisions"):
        names(spec[kind], "/"+kind)
    fields(data, "/data", spec["params"])
    values = dict(data)
    axes = {k: ordered(d, "/sets/"+k) for k, d in spec["sets"].items()}
    builder = Expansion(axes, spec["schema"] == DYNAMIC)
    problem = dict(schema="orproof.problem.v1", direction=spec["direction"], decisions={})
    problem["params"] = {k: builder.declaration(k, v, "/params/"+k, values) for k, v in spec["params"].items()}
    origins = {}

    def term(expr, path):
        result = builder.term(expr, path)
        if builder.dynamic:
            MODULE.check(result, path)
        origins.update(builder.origins(result, path, keys))
        return result

    def predicates(key):
        if type(spec[key]) is not list:
            raise Diagnostic("E_TYPE", "/"+key, "predicates", type(spec[key]).__name__)
        return [term(t, f"/{key}/{i}") for i, t in enumerate(spec[key])]

    problem["assumptions"] = predicates("assumptions")
    for key, decl in spec["decisions"].items():
        path = "/decisions/"+key
        fields(decl, path, ("type", "domain"))
        kind = builder.declaration(key, decl["type"], path+"/type")
        problem["decisions"][key] = dict(type=kind, domain=decl["domain"])
    problem["constraints"] = predicates("constraints")
    problem["objective"] = term(spec["objective"], "/objective")
    MODULE.encode(problem, "/problem")
    MODULE.encode(values, "/instance")
    return dict(problem=problem, data=values, sets=axes, layouts=builder.layouts, reads=origins)


def expand(spec, data, *, points=4096, work=1_000_000):
    """Check every reached lookup before exporting the ordinary problem and instance."""
    key_terms = {}
    result = _lower(spec, data, key_terms)
    current_env = None
    model = declare(result["problem"])
    try:
        instance = model.bind(result["data"])
        domain = decision_domain(instance, points)
        if domain is None:
            raise Diagnostic("E_BUDGET", "/decisions", points, "too large")
        def observe(t, _):
            nonlocal work
            work -= 1
            if work < 0:
                raise Diagnostic("E_BUDGET", t.path, "bounded domain check", "exhausted")
        checks = {}
        observed = {path: Counter() for path in key_terms}
        def collect(terms):
            batch = []
            for t in terms:
                for goal in obligations(t):
                    row = goal.record()
                    row["reached"] = 0
                    checks[row["path"]] = row
                    batch.append((goal, row))
            return batch
        def visit(batch, env):
            nonlocal current_env
            current_env = env
            for goal, row in batch:
                reached = goal.check(env, observe)
                row["reached"] += reached
                path = row["path"]
                if reached and path in observed:
                    # All finite binders have been expanded. Only Boolean guards remain.
                    index = goal.term.args[1].evaluate(env, observe=observe)
                    keys = result["layouts"][result["reads"][path]["map"]]["keys"]
                    key = key_terms[path].evaluate(env, observe=observe)
                    if keys[index] != key:
                        raise Diagnostic("E_COVERAGE", path, "matching key", key)
                    observed[path][key] += reached
        params = dict(instance.parameters)
        visit(collect(model.assumptions), params)
        batch = collect((*model.constraints, model.objective))
        count, assignments = domain
        visited = 0
        for point in assignments:
            visit(batch, {**params, **point})
            visited += 1
        if visited != count or {k for k,r in checks.items() if r["rule"] == "index"} != set(result["reads"]):
            raise Diagnostic("E_COVERAGE", "/decisions", "all assignments and reads", "incomplete")
    except Diagnostic as exc:
        if exc.code == "E_INDEX" and exc.path in result["reads"]:
            row = result["reads"][exc.path]
            if exc.path in key_terms:
                if current_env is None:
                    # A parameter assumption failed during binding, before decision enumeration.
                    current_env = {}
                    for decl in model.params:
                        current_env[decl.name] = decl.bind(result["data"], current_env, "/data")
                row = dict(row, key=key_terms[exc.path].evaluate(current_env))
            raise Diagnostic("E_KEY", row["source"]+"/2", "present map key", row) from exc
        raise
    for path, counts in observed.items():
        result["reads"][path]["observed"] = [[k, n] for k, n in sorted(counts.items())]
    result.update(schema=REPORT_SCHEMA, status="instance_checked", source=identity(spec["schema"], [spec, data]),
                  instance=instance.id, decisions=count, goals=list(checks.values()),
                  translation_proof="open", family="open", acceptance="open")
    return dict(result, digest=identity(REPORT_SCHEMA, result))
