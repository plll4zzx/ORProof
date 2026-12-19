"""Exact interval enclosures for typed finite-box arithmetic."""
from dataclasses import dataclass

from core.math import Diagnostic, Vector


@dataclass(frozen=True)
class Interval:
    lo: object
    hi: object

    def constant(self, path):
        if self.lo != self.hi:
            raise Diagnostic("E_INTERVAL", path, "a fixed extent", [self.lo, self.hi])
        return self.lo


def _combine(op, x, y, path):
    a, b, c, d = x.lo, x.hi, y.lo, y.hi
    if op == "+":
        return Interval(a + c, b + d)
    if op == "-":
        return Interval(a - d, b - c)
    if op == "*":
        values = (a*c, a*d, b*c, b*d)
        return Interval(min(values), max(values))
    if op == "min":
        return Interval(min(a, c), min(b, d))
    if op == "max":
        return Interval(max(a, c), max(b, d))
    if op == "ceil_div":
        if c <= 0:
            raise Diagnostic("E_ZERO", path, "strictly positive divisor throughout box", c)
        return Interval((a + d - 1) // d, (b + c - 1) // c)
    if op == "<=":
        return Interval(b <= c, a <= d)
    if op == "<":
        return Interval(b < c, a < d)
    if op == "==":
        return Interval(a == b == c == d, a <= d and c <= b)
    if op == "and":
        return Interval(a and c, b and d)
    if op == "or":
        return Interval(a or c, b or d)
    raise Diagnostic("E_INTERVAL", path, "supported interval operation", op)


def enclose(term, env, spend, bound=()):
    """Every defined result lies in this interval. Unsupported partial terms fail closed."""
    spend(1)
    op, args = term.op, term.args
    if op == "global":
        return env[term.value]
    if op == "literal":
        return Interval(term.value, term.value)
    if op == "local":
        return bound[term.value]
    x = enclose(args[0], env, spend, bound)
    if op in ("sum", "maximum"):
        n = x.constant(args[0].path)
        if not n:
            return Interval(0, 0) if op == "sum" else enclose(args[2], env, spend, bound)
        value = None
        for i in range(n):
            item = enclose(args[1], env, spend, (Interval(i, i), *bound))
            value = item if value is None else _combine("+" if op == "sum" else "max", value, item, term.path)
        return value
    if op == "and" and not x.hi or op == "or" and x.lo:
        return x
    y = enclose(args[1], env, spend, bound)
    if op == "at":
        if not 0 <= y.lo <= y.hi < len(x):
            raise Diagnostic("E_INDEX", term.path, len(x), [y.lo, y.hi])
        spend(y.hi - y.lo + 1)
        part = x[y.lo:y.hi+1]
        return Interval(min(v.lo for v in part), max(v.hi for v in part))
    return _combine(op, x, y, term.path)


class Layout:
    """Flatten decisions in declaration order and retain vector lengths for decoding."""
    def __init__(self, instance, spend):
        self.instance = instance
        self.spend = spend
        params = dict(instance.parameters)
        self.constants = {}
        for k, v in params.items():
            if isinstance(v, tuple):
                spend(len(v))
                self.constants[k] = tuple(Interval(x, x) for x in v)
            else:
                self.constants[k] = Interval(v, v)
        root = []
        self.slots = []
        for decl in instance.problem.decisions:
            vector = isinstance(decl.kind, Vector)
            size = decl.kind.size if vector else 1
            if type(size) is str:
                size = params[size]
            spend(size)
            self.slots.append((decl.name, len(root), size, vector))
            root.extend([decl.domain] * size)
        self.root = tuple(root)

    def check_box(self, raw, path):
        self.spend(len(self.root) + 1)
        if type(raw) is not list or len(raw) != len(self.root):
            raise Diagnostic("E_REGION", path, len(self.root), "wrong number of axes")
        for i, (pair, (lo, hi)) in enumerate(zip(raw, self.root)):
            if (type(pair) is not list or len(pair) != 2 or any(type(x) is not int for x in pair)
                    or not lo <= pair[0] <= pair[1] <= hi):
                raise Diagnostic("E_REGION", f"{path}/{i}", [lo, hi], pair)
        return tuple(map(tuple, raw))

    def unpack(self, values):
        return {k: values[start:start+n] if vector else values[start]
                for k, start, n, vector in self.slots}

    def bounds(self, box):
        self.spend(1 + len(box))
        env = self.constants.copy()
        env.update(self.unpack(tuple(Interval(*pair) for pair in box)))
        p = self.instance.problem
        cost = enclose(p.objective, env, self.spend)
        excluded = tuple(i for i, term in enumerate(p.constraints)
                         if not enclose(term, env, self.spend).hi)
        return (cost.lo if p.direction == "minimize" else cost.hi), excluded
