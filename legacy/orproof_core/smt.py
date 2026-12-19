"""Optional induction checks over the fixed instance and arbitrary loop states.

This backend answers local implications. A satisfying assignment can be unreachable.
"""
from functools import reduce, lru_cache

from .ir import OPS, evaluate
from .model import need


class InductionSession:
    """Keep one generation of proved implications for edits on a fixed model."""

    def __init__(self, model, timeout_ms=1500):
        self.model = model
        self.timeout_ms = timeout_ms
        self._valid = {}
        self._previous = None

    def check(self, program):
        valid, reused = {}, []
        current = _induction(self.model, program, self.timeout_ms, self._valid, valid, reused)
        if self._previous is not None:
            current["incremental"] = {
                "previous": self._previous[0],
                "previous_status": self._previous[1],
                "reused": reused,
                "invalidated": sorted(set(self._valid) - set(reused)),
                "rechecked": sorted(set(current.get("goals", {})) - set(reused)),
            }
        self._previous = (program.digest, current["status"])
        self._valid = valid
        return current


def induction(model, program, timeout_ms=1500, previous=None):
    session = InductionSession(model, timeout_ms)
    if previous is not None:
        session.check(previous)
    return session.check(program)


def _induction(model, program, timeout_ms, previous, valid, reused):
    try:
        import z3 as z
    except ImportError as error:
        raise ValueError("E_BACKEND: --smt requires z3-solver") from error
    need(model.scope == program.scope, "E_SCOPE: program compiled for different input")

    def constant(v):
        if type(v) is tuple:
            return tuple(map(z.IntVal, v))
        return z.BoolVal(v) if type(v) is bool else z.IntVal(v)

    def symbol(k, v):
        if type(v) is tuple:
            return tuple(z.Int(f"{k}[{i}]") for i in range(len(v)))
        return z.Bool(k) if type(v) is bool else z.Int(k)

    inputs = {k: constant(v) for k, v in program.inputs.items()}
    try:
        state = {
            k: symbol(k, evaluate(e, program.inputs, model))
            for k, e in program.entry.payload.items()
        }
    except ValueError as error:
        return {"status": "open", "reason": str(error)}
    env = {**inputs, **state}

    def select(xs, index):
        value = z.IntVal(0)
        for i, item in enumerate(xs):
            value = z.If(index == i, item, value)
        return value

    def objective(plan):
        if len(plan) != len(model.box):
            return z.BoolVal(False), z.IntVal(0)
        point = dict(zip(model.box, plan))

        def calc(t):
            op = t[0]
            if op == "num":
                return z.IntVal(t[1])
            if op == "var":
                return point[t[1]]
            if op in ("+", "-", "*"):
                return OPS[op](calc(t[1]), calc(t[2]))
            if op == "sum":
                return z.Sum([calc(x) for x in t[1]])
            if op in ("min", "max"):
                return reduce(
                    lambda a, b: z.If(a < b if op == "min" else a > b, a, b), map(calc, t[1])
                )
            if op == "select":
                return select(tuple(map(calc, t[2])), calc(t[1]))
            raise ValueError("unsupported model operator")

        valid = [z.And(lo <= point[k], point[k] <= hi) for k, (lo, hi) in model.box.items()]
        for op, t in model.rules:
            if op == "unique":
                if len(t) > 1:
                    valid.append(z.Distinct(*map(calc, t)))
            elif op in ("eq", "le"):
                valid.append(calc(t) == 0 if op == "eq" else calc(t) <= 0)
            else:
                raise ValueError("unsupported model constraint")
        return z.And(*valid), model.sign * calc(model.obj)

    @lru_cache(None)
    def translate(expr):
        """Return (value, defined). Track lazy conditionals and partial operations."""
        op = expr.op
        if op == "var":
            return env[expr.value], z.BoolVal(True)
        if op == "literal":
            return constant(expr.value), z.BoolVal(True)
        args = [translate(e) for e in expr.args]
        a = tuple(x for x, ok in args)
        ok = z.And(*(ok for x, ok in args))
        if op == "defined":
            return ok, z.BoolVal(True)
        if op in OPS:
            return OPS[op](*a), ok
        if op == "not":
            return z.Not(a[0]), ok
        if op in ("and", "or"):
            value, valid = z.BoolVal(op == "and"), z.BoolVal(True)
            for child, defined in args:
                active = value if op == "and" else z.Not(value)
                valid = z.And(valid, z.Implies(active, defined))
                value = z.And(value, child) if op == "and" else z.Or(value, child)
            return value, valid
        if op == "ite":
            cond, x, y = a
            valid = z.And(args[0][1], z.If(cond, args[1][1], args[2][1]))
            if type(x) is tuple:
                need(len(x) == len(y), "variable vector length")
                return tuple(z.If(cond, i, j) for i, j in zip(x, y)), valid
            return z.If(cond, x, y), valid
        if op == "vector":
            return a, ok
        if op == "fill":
            size = z.simplify(a[0])
            need(z.is_int_value(size) and 0 <= size.as_long() <= 4096, "non-static or large fill")
            return (a[1],) * size.as_long(), ok
        if op == "len":
            return z.IntVal(len(a[0])), ok
        if op == "sum":
            return sum(a[0], z.IntVal(0)), ok
        if op == "between":
            v, lo, hi = a
            return z.And(*(z.And(lo <= x, x <= hi) for x in v)), ok
        if op == "dot":
            x, y = a
            return sum((i * j for i, j in zip(x, y)), z.IntVal(0)), z.And(ok, len(x) == len(y))
        if op in ("index", "put", "prefix_sum"):
            v, i = a[:2]
            if op == "prefix_sum":
                total = sum((z.If(j < i, x, 0) for j, x in enumerate(v)), z.IntVal(0))
                return total, z.And(ok, 0 <= i, i <= len(v))
            valid = z.And(ok, 0 <= i, i < len(v))
            if op == "index":
                return select(v, i), valid
            return tuple(z.If(i == j, a[2], x) for j, x in enumerate(v)), valid
        if op == "abs":
            return z.If(a[0] >= 0, a[0], -a[0]), ok
        if op == "max":
            return z.If(a[0] >= a[1], a[0], a[1]), ok
        if op == "min":
            return z.If(a[0] <= a[1], a[0], a[1]), ok
        if op in ("cost", "feasible"):
            valid, cost = objective(a[0])
            return (valid, ok) if op == "feasible" else (cost, z.And(ok, valid))
        raise ValueError("unsupported operator " + op)

    def holds(term):
        value, defined = translate(term)
        return z.And(defined, value)

    def check(goal):
        solver = z.Solver()
        solver.set(timeout=timeout_ms)
        try:
            solver.add(*(holds(e) for e in goal.context))
            solver.add(z.Not(holds(goal.predicate)))
            result = solver.check()
            if result == z.unsat:
                return {"status": "valid"}
            if result == z.sat:
                m = solver.model()
                return {
                    "status": "countermodel",
                    "assignment": {d.name(): str(m[d]) for d in m.decls()},
                }
            return {"status": "unknown", "reason": solver.reason_unknown()}
        except (ValueError, z.Z3Exception) as error:
            return {"status": "open", "reason": str(error)}

    # Entry expressions determine the sorts and vector lengths of arbitrary states.
    # Initial values themselves occur in the initialization obligations.
    layout = tuple(
        sorted(
            (k, e.sort, len(state[k]) if isinstance(state[k], tuple) else None)
            for k, e in program.entry.payload.items()
        )
    )
    dependencies = (model.scope, tuple(sorted(program.inputs.items())), layout)
    goals = {}
    for g in program.goals:
        key = (dependencies, g.context, g.predicate)
        if previous.get(g.name) == key:
            goals[g.name] = {"status": "valid"}
            reused.append(g.name)
        else:
            goals[g.name] = check(g)
        if goals[g.name]["status"] == "valid":
            valid[g.name] = key
    translate.cache_clear()
    return {
        "backend": "z3 " + z.get_version_string(),
        "scope": "fixed_input_local_implications",
        "status": "valid" if all(r["status"] == "valid" for r in goals.values()) else "open",
        "goals": goals,
    }
