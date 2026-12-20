"""Check a task's declared dimensions on its existing typed terms, before execution."""
import re

from core.math import Diagnostic, Vector, fields, identity


def multiply(a, b, sign=1):
    result = dict(a)
    for name, power in b.items():
        result[name] = result.get(name, 0) + sign * power
        if not result[name]:
            del result[name]
    return dict(sorted(result.items()))


def parse(label, path):
    # '*' and '/' associate to the left. An atom represents an exact unit,
    # not a family of compatible scales (e.g. kg and g remain different).
    if type(label) is not str or not 0 < len(label) <= 128:
        raise Diagnostic("E_UNIT", path, "unit expression of length 1..128", label)
    result = {}
    op = "*"
    for token in re.split(r"([*/])", label):
        if token in ("*", "/"):
            op = token
            continue
        if token != "1" and not token.isidentifier():
            raise Diagnostic("E_UNIT", path, "unit atom, product or quotient", label)
        if token in ("1", "count", "binary", "index", "dimensionless") or token.endswith("_index"):
            continue
        result = multiply(result, {token: 1}, 1 if op == "*" else -1)
    return result


def unify(a, b, path):
    # None denotes an unannotated numeral. A declared, dimensionless
    # quantity is {}, which cannot be silently converted into a physical unit.
    if a is None:
        return b
    if b is not None and a != b:
        raise Diagnostic("E_UNIT", path, a, b)
    return a


def check(contract, units):
    model = contract.problem
    fields(units, "/units", ("parameters", "decisions", "objective"))
    env, trace = {}, {}
    for role, declarations in (("parameters", model.params), ("decisions", model.decisions)):
        prefix = "/units/"+role
        fields(units[role], prefix, (d.name for d in declarations))
        for d in declarations:
            env[d.name] = parse(units[role][d.name], prefix+"/"+d.name)
    objective = parse(units["objective"], "/units/objective")
    for decl in (*model.params, *model.decisions):
        kind = decl.kind
        if isinstance(kind, Vector) and isinstance(kind.size, str):
            unify({}, env[kind.size], "/units/parameters/"+kind.size)

    def infer(t):
        op = t.op
        children = [infer(x) for x in t.args]
        if op == "literal":
            dim = {} if t.kind == "Bool" else None
        elif op == "local":
            dim = {}
        elif op == "global":
            dim = env[t.value]
        elif op == "at":
            unify({}, children[1], t.args[1].path)
            dim = children[0]
        elif op in ("sum", "maximum"):
            unify({}, children[0], t.args[0].path)
            dim = children[1]
            if op == "maximum":
                dim = unify(dim, children[2], t.args[2].path)
        elif op in ("*", "ceil_div"):
            a, b = children
            dim = None if a is b is None else multiply(a or {}, b or {}, -1 if op == "ceil_div" else 1)
        elif op in ("+", "-", "min", "max", "<", "<=", "=="):
            dim = unify(*children, t.args[1].path)
            if t.kind == "Bool":
                dim = {}
        elif op in ("and", "or"):
            dim = {}
        else:
            raise Diagnostic("E_CAPABILITY", t.path, "known dimensional rule", op)
        trace[t.path] = dict(term=t.id, powers=dim)
        return dim

    for predicate in (*model.assumptions, *model.constraints):
        unify({}, infer(predicate), predicate.path)
    unify(objective, infer(model.objective), model.objective.path)
    for goal in contract.guarantees:
        if goal.bound is not None:
            unify(objective, infer(goal.bound), goal.bound.path)
    result = dict(schema="orproof.dimensions.v1", model=model.id, contract=contract.id,
                  labels=units, variables=env, objective=objective, terms=trace)
    return dict(result, id=identity("orproof.dimensions.v1", result))
