"""ORProof. Finite-domain minimization/maximization by verified box coverage.
Input syntax is a closed subset of expressions, never evaluated as Python.
"""
import ast
import json
import re
from dataclasses import dataclass
from hashlib import sha256


def need(cond, message):
    if not cond:
        raise ValueError(message)


def literal(v):
    if type(v) is int:
        return ("num", v)
    need(type(v) is list and v, "expected an integer or nonempty array")
    return ("array", tuple(map(literal, v)))


def const(t):
    need(t[0] == "num", "expected a compile-time integer")
    return t[1]


def items(t):
    need(t[0] == "array", "expected an array")
    return t[1]


def scalar(t):
    need(t[0] != "array", "expected a scalar expression")
    return t


def tensor_select(t, index):
    a = items(t)
    if index[0] == "num":
        i = const(index)
        need(0 <= i < len(a), "index outside array")
        return a[i]
    if any(v[0] == "array" for v in a):
        rows = [items(v) for v in a]
        need(len(set(map(len, rows))) == 1, "ragged array")
        return ("array", tuple(tensor_select(("array", col), index) for col in zip(*rows)))
    return ("select", scalar(index), a)


def expr(n, env):
    if isinstance(n, ast.Name):
        need(n.id in env, "unbound " + n.id)
        return env[n.id]
    if isinstance(n, ast.Constant):
        return literal(n.value)
    if isinstance(n, ast.Subscript):
        return tensor_select(expr(n.value, env), expr(n.slice, env))
    if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
        t = scalar(expr(n.operand, env))
        return ("num", -t[1]) if t[0] == "num" else ("*", ("num", -1), t)
    if isinstance(n, ast.BinOp):
        a, b = scalar(expr(n.left, env)), scalar(expr(n.right, env))
        op = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.Mod: "%"}.get(type(n.op))
        need(op, "unsupported operator")
        if a[0] == b[0] == "num":
            x, y = const(a), const(b)
            if op == "%":
                need(y > 0, "modulus must be positive")
                return literal(x % y)
            return literal({"+": x + y, "-": x - y, "*": x * y}[op])
        need(op != "%", "modulo requires constants")
        return (op, a, b)
    if isinstance(n, ast.Call) and isinstance(n.func, ast.Name):
        fn = n.func.id
        need(not n.keywords and fn in ("sum", "max", "min") and n.args, "invalid reduction")
        if len(n.args) == 1 and isinstance(n.args[0], ast.GeneratorExp):
            g = n.args[0]
            need(len(g.generators) == 1, "one loop per reduction")
            it = g.generators[0]
            r = it.iter
            need(
                not it.ifs
                and not it.is_async
                and isinstance(it.target, ast.Name)
                and isinstance(r, ast.Call)
                and isinstance(r.func, ast.Name)
                and r.func.id == "range"
                and len(r.args) == 1
                and not r.keywords,
                "expected for i in range(n)",
            )
            length = const(expr(r.args[0], env))
            if fn == "sum" and length == 0:
                return literal(0)
            args = [expr(g.elt, {**env, it.target.id: literal(i)}) for i in range(length)]
        else:
            args = [expr(x, env) for x in n.args]
        need(args, "empty reduction")
        return (fn, tuple(map(scalar, args)))
    raise ValueError("unsupported expression " + type(n).__name__)


def interval(t, box):
    op = t[0]
    if op == "num":
        return t[1], t[1]
    if op == "var":
        return box[t[1]]
    if op == "select":
        l, h = interval(t[1], box)
        need(0 <= l <= h < len(t[2]), "cannot prove index range")
        a = [interval(t[2][j], box) for j in range(l, h + 1)]
        return min(x for x, y in a), max(y for x, y in a)
    if op in ("sum", "min", "max"):
        f = {"sum": sum, "min": min, "max": max}[op]
        a = list(zip(*(interval(v, box) for v in t[1])))
        return f(a[0]), f(a[1])
    a, b = interval(t[1], box)
    c, d = interval(t[2], box)
    if op == "+":
        return a + c, b + d
    if op == "-":
        return a - d, b - c
    need(op == "*", "bad expression")
    p = (a * c, a * d, b * c, b * d)
    return min(p), max(p)


def possible(r, box):
    if r[0] == "unique":
        vals = [interval(v, box) for v in r[1]]
        fixed = [a for a, b in vals if a == b]
        return len(fixed) == len(set(fixed))
    l, h = interval(r[1], box)
    return l <= 0 and (r[0] != "eq" or h >= 0)


def identity(value):
    data = json.dumps(value, sort_keys=True, separators=(",", ":"))
    return sha256(data.encode("utf8")).hexdigest()


@dataclass(frozen=True)
class Scope:
    problem: str
    instance: str
    direction: str
    semantics: str = "integer-box.v1"


class Model:
    def __init__(self, text, data=None):
        self.env = {}
        self.box = {}
        self.rules = []
        self.obj = None
        self.has_variables = False
        if data is None:
            data = {}
        need(type(data) is dict, "E_DATA: expected parameter object")
        pending = data.copy()
        source = []
        for no, s in enumerate(text.splitlines(), 1):
            s = s.split("#")[0].strip()
            if not s:
                continue
            source.append(s)
            try:
                declaration = re.fullmatch(r"param ([a-zA-Z]\w*)(?:\[(\w+)\])?", s)
                if declaration:
                    name = declaration[1]
                    need(name in pending, "E_DATA: missing parameter " + name)
                    need(name not in self.env, "duplicate name")
                    value = pending.pop(name)
                    if declaration[2]:
                        size = const(expr(ast.parse(declaration[2], mode="eval").body, self.env))
                        need(
                            type(value) is list
                            and len(value) == size
                            and all(type(v) is int for v in value),
                            f"E_DATA: {name} must be an integer vector of length {size}",
                        )
                        self.env[name] = ("array", tuple(map(literal, value)))
                    else:
                        self.env[name] = literal(value)
                else:
                    self.statement(s)
            except (ValueError, SyntaxError) as e:
                raise ValueError(f"line {no}: {e}") from e
        need(not pending, "E_DATA: unused or fixed parameter " + str(list(pending)))
        need(self.has_variables and self.obj is not None, "need variables and one objective")
        interval(self.obj, self.box)
        for r in self.rules:
            possible(r, self.box)
        self.scope = Scope(
            identity(source), identity([source, data]), "minimize" if self.sign == 1 else "maximize"
        )

    def statement(self, s):
        a = re.fullmatch(r"param ([a-zA-Z]\w*)\s*=\s*(.*)", s)
        v = re.fullmatch(r"var ([a-zA-Z]\w*)(?:\[(\w+)\])? in (-?\w+)\.\.(-?\w+)", s)
        if a or v:
            name = (a or v)[1]
            need(name not in self.env, "duplicate name")
            if a:
                self.env[name] = literal(json.loads(a[2]))
                return

            def number(q):
                return const(expr(ast.parse(q, mode="eval").body, self.env))

            n = number(v[2]) if v[2] else 1
            lo, hi = number(v[3]), number(v[4])
            need(n >= 0 and lo <= hi, "empty domain")
            self.has_variables = True
            keys = [f"{name}[{i}]" for i in range(n)] if v[2] else [name]
            self.box.update({k: (lo, hi) for k in keys})
            self.env[name] = ("array", tuple(("var", k) for k in keys)) if v[2] else ("var", name)
            return
        kw, _, raw = s.partition(" ")
        n = ast.parse(raw, mode="eval").body
        if kw == "require":
            if (
                isinstance(n, ast.Call)
                and isinstance(n.func, ast.Name)
                and n.func.id == "all_different"
            ):
                need(len(n.args) == 1 and not n.keywords, "expected all_different(array)")
                self.rules.append(("unique", tuple(map(scalar, items(expr(n.args[0], self.env))))))
                return
            need(isinstance(n, ast.Compare) and len(n.ops) == 1, "one comparison required")
            op = n.ops[0]
            need(isinstance(op, (ast.LtE, ast.GtE, ast.Eq)), "expected <=, >= or ==")
            lhs, rhs = scalar(expr(n.left, self.env)), scalar(expr(n.comparators[0], self.env))
            if isinstance(op, ast.GtE):
                lhs, rhs = rhs, lhs
            self.rules.append(("eq" if isinstance(op, ast.Eq) else "le", ("-", lhs, rhs)))
            return
        need(kw in ("minimize", "maximize") and self.obj is None, "expected one objective")
        self.sign = 1 if kw == "minimize" else -1
        self.obj = ("*", ("num", self.sign), scalar(expr(n, self.env)))

    def lower(self, box):
        if not all(possible(r, box) for r in self.rules):
            return None
        return interval(self.obj, box)[0]

    def value(self, point):
        need(type(point) is dict and point.keys() == self.box.keys(), "wrong assignment keys")
        for k, (a, b) in self.box.items():
            need(type(point[k]) is int and a <= point[k] <= b, "outside domain")
        val = self.lower({k: (v, v) for k, v in point.items()})
        need(val is not None, "infeasible witness")
        return val
