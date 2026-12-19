"""Typed terms. Lexical indices use de Bruijn distances, globals retain external names."""
from dataclasses import dataclass, field, replace
from typing import Tuple, Union

from .data import Diagnostic, NUMERIC, canonical, identity, scalar


@dataclass(frozen=True)
class Vector:
    size: Union[str, int]
    element: str


@dataclass(frozen=True)
class Term:
    op: str
    kind: Union[str, Vector]
    args: Tuple["Term", ...] = ()
    value: object = None
    path: str = field(default="", compare=False)

    def key(self):
        kind = self.kind
        if isinstance(kind, Vector):
            kind = ["Vec", kind.size, kind.element]
        return [self.op, kind, canonical(self.value), [arg.key() for arg in self.args]]

    @property
    def id(self):
        return identity("term", self.key())

    def evaluate(self, env, bound=(), observe=None):
        op, args = self.op, self.args
        if observe is not None and op != "at":
            observe(self, None)
        if op == "literal":
            return self.value
        if op == "local":
            if self.value >= len(bound):
                raise Diagnostic("E_BINDER", self.path, "bound index", self.value)
            return bound[self.value]
        if op == "global":
            if self.value not in env:
                raise Diagnostic("E_UNBOUND", self.path, "bound symbol", self.value)
            return env[self.value]
        # Indexing observes only the selected element, never a whole input vector.
        a = args[0].evaluate(env, bound, None if op == "at" else observe)
        if op == "sum":
            zero = scalar(self.kind, 0, self.path)
            return sum((args[1].evaluate(env, (i, *bound), observe) for i in range(a)), zero)
        if op == "maximum":
            # The explicit empty-domain value is not a lower bound on nonempty maxima.
            if observe is not None:
                observe(self, max(0, a - 1))
            value = (max(args[1].evaluate(env, (i, *bound), observe) for i in range(a))
                     if a else args[2].evaluate(env, bound, observe))
            return scalar(self.kind, value, self.path)
        if op == "and" and not a:
            return False
        if op == "or" and a:
            return True
        b = args[1].evaluate(env, bound, observe)
        if op == "ceil_div":
            if b == 0:
                raise Diagnostic("E_ZERO", args[1].path, "positive divisor", b)
            return (a + b - 1) // b
        if op == "at":
            if observe is not None:
                observe(self, b)
            if not 0 <= b < len(a):
                raise Diagnostic("E_INDEX", args[1].path, f"0 <= index < {len(a)}", b)
            return a[b]
        result = OPERATIONS[op](a, b)
        return scalar(self.kind, result, self.path)


OPERATIONS = {
    "+": lambda a, b: a + b, "-": lambda a, b: a - b, "*": lambda a, b: a * b,
    "<=": lambda a, b: a <= b, "==": lambda a, b: a == b, "<": lambda a, b: a < b,
    "min": min, "max": max, "and": lambda a, b: a and b, "or": lambda a, b: a or b,
}


def require_kind(term, allowed):
    if term.kind not in allowed:
        raise Diagnostic("E_TYPE", term.path, list(allowed), str(term.kind))


def elaborate(node, symbols, path="/term", locals_=()):
    if type(node) is str:
        if node in locals_:
            return Term("local", "Nat", value=locals_.index(node), path=path)
        if node not in symbols:
            raise Diagnostic("E_UNBOUND", path, "declared symbol", node)
        return Term("global", symbols[node], value=node, path=path)
    if type(node) in (int, dict, bool):
        kind = ("Bool" if type(node) is bool else "Rat" if type(node) is dict
                else "Int" if node < 0 else "Nat")
        return Term("literal", kind, value=scalar(kind, node, path), path=path)
    if type(node) is not list or not node or type(node[0]) is not str:
        raise Diagnostic("E_TERM", path, "literal, reference or application", type(node).__name__)
    op = node[0]
    if op not in OPERATIONS and op not in ("sum", "maximum", "ceil_div", "at"):
        raise Diagnostic("E_OPERATOR", path + "/0", "supported operator", op)
    arity = {"sum": 3, "maximum": 4}.get(op, 2)
    if len(node) != arity + 1:
        raise Diagnostic("E_ARITY", path, arity, len(node) - 1)

    def child(i, scope=locals_):
        return elaborate(node[i], symbols, f"{path}/{i}", scope)

    if op in ("sum", "maximum"):
        name = node[1]
        if type(name) is not str or not name.isidentifier():
            raise Diagnostic("E_NAME", path + "/1", "identifier", name)
        size = child(2)
        require_kind(size, ("Nat",))
        body = child(3, (name, *locals_))
        require_kind(body, NUMERIC)
        if op == "maximum":
            fallback = child(4)
            require_kind(fallback, NUMERIC)
            kind = max(body.kind, fallback.kind, key=NUMERIC.index)
            return Term(op, kind, (size, body, fallback), path=path)
        return Term(op, body.kind, (size, body), path=path)
    a, b = child(1), child(2)
    if op == "ceil_div":
        require_kind(a, ("Nat",))
        require_kind(b, ("Nat",))
        kind = "Nat"
    elif op == "at":
        if not isinstance(a.kind, Vector):
            raise Diagnostic("E_TYPE", a.path, "Vec", str(a.kind))
        require_kind(b, ("Nat", "Int"))
        kind = a.kind.element
    elif op in ("and", "or"):
        require_kind(a, ("Bool",))
        require_kind(b, ("Bool",))
        kind = "Bool"
    else:
        require_kind(a, NUMERIC)
        require_kind(b, NUMERIC)
        width = max(NUMERIC.index(a.kind), NUMERIC.index(b.kind), int(op == "-"))
        kind = "Bool" if op in ("<=", "<", "==") else NUMERIC[width]
    return Term(op, kind, (a, b), path=path)


def substitute(term, name, replacement):
    """Only closed local scopes may enter a substitution. Globals cannot be captured."""
    def check_scope(t, depth):
        if t.op == "local" and not 0 <= t.value < depth:
            raise Diagnostic("E_CAPTURE", t.path, "closed replacement", t.value)
        for i, arg in enumerate(t.args):
            check_scope(arg, depth + int(t.op in ("sum", "maximum") and i == 1))

    def visit(t):
        if t.op == "global" and t.value == name:
            require_kind(replacement, (t.kind,))
            return replacement
        return replace(t, args=tuple(visit(arg) for arg in t.args))

    check_scope(replacement, 0)
    return visit(term)
