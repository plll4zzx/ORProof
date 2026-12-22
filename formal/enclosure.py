"""Translate typed terms to Lean box arithmetic independently of scalar rendering.

The kernel compares the point semantics of this tree to the scalar model before
using any bounds. Denominators are positive constants known at specialization.
"""
from dataclasses import dataclass
from fractions import Fraction
from math import lcm

from core.math import Diagnostic
from core.revision import require


@dataclass(frozen=True)
class Scaled:
    tree: str
    denominator: int = 1

    def at(self, scale):
        factor, rest = divmod(scale, self.denominator)
        if rest or factor <= 0:
            raise ValueError("nonintegral scale")
        return self.tree if factor == 1 else f"(.mul (.const {factor}) {self.tree})"


def literal(value):
    if type(value) is bool:
        return "(.truth true)" if value else "(.truth false)"
    q = Fraction(value)
    return Scaled(f"(.const ({q.numerator}))", q.denominator)


def combine(op, a, b):
    if op == "*":
        return Scaled(f"(.mul {a.tree} {b.tree})", a.denominator * b.denominator)
    if op in ("and", "or"):
        return f"(.{'both' if op == 'and' else 'either'} {a} {b})"
    unit = lcm(a.denominator, b.denominator)
    tag = {"+": "add", "-": "sub", "min": "least", "max": "greatest",
           "<": "lt", "<=": "le", "==": "eq"}[op]
    node = f"(.{tag} {a.at(unit)} {b.at(unit)})"
    return node if op in ("<", "<=", "==") else Scaled(node, unit)


def model_and_meter(ledger, layout, scale):
    slots = {name: (start, size, vector) for name, start, size, vector in ledger.layout.slots}
    remaining = 4096

    def visit(term):
        nonlocal remaining
        remaining -= 1
        if remaining < 0:
            raise Diagnostic("E_BUDGET", term.path, "4096 expanded terms", "exceeded")

    def emit(term, bound=()):
        visit(term)
        op, args = term.op, term.args
        if op == "global" and term.value in slots:
            start, _, vector = slots[term.value]
            require(not vector, "E_ENCODING", term.path, "scalar or indexed vector", term.value)
            return Scaled(f"(.coord {start})")
        if op == "at" and args[0].value in slots:
            start, size, vector = slots[args[0].value]
            i = layout.static(args[1], bound)
            require(vector and 0 <= i < size, "E_INDEX", term.path, size, i)
            return Scaled(f"(.coord {start + i})")
        if op in ("literal", "local", "global", "at"):
            return literal(layout.static(term, bound))
        if op in ("sum", "maximum"):
            n = layout.static(args[0], bound)
            if n == 0:
                return literal(0) if op == "sum" else emit(args[2], bound)
            acc = emit(args[1], (0, *bound))
            for i in range(1, n):
                acc = combine("+" if op == "sum" else "max", acc, emit(args[1], (i, *bound)))
            return acc
        a = emit(args[0], bound)
        if op == "ceil_div":
            d = layout.static(args[1], bound)
            require(type(d) is int and d > 0 and a.denominator == 1, "E_ENCODING", term.path,
                    "natural numerator and static positive divisor", d)
            return Scaled(f"(.div (.add {a.tree} (.const {d-1})) {d-1})")
        return combine(op, a, emit(args[1], bound))

    def fixed(term, bound=()):
        # Count source nodes, before denominator scaling or unrolling. Every
        # index admitted by emit is static, so its interval has one element.
        op, args = term.op, term.args
        if op in ("sum", "maximum"):
            n = layout.static(args[0], bound)
            head = 1 + fixed(args[0], bound)
            if not n:
                return head + (0 if op == "sum" else fixed(args[2], bound))
            return head + sum(fixed(args[1], (i, *bound)) for i in range(n))
        return 1 + int(op == "at") + sum(fixed(arg, bound) for arg in args)

    def predicate(term):
        if term.op not in ("and", "or"):
            test = emit(term)
            units = fixed(term)
            return test, f"(.atom {test} {units})", units
        visit(term)
        a, left, x = predicate(term.args[0])
        b, right, y = predicate(term.args[1])
        tag = "both" if term.op == "and" else "either"
        return combine(term.op, a, b), f"(.{tag} {left} {right})", 1 + x + y

    problem = ledger.instance.problem
    cost = emit(problem.objective).at(scale)
    base = 1 + len(ledger.root.box) + fixed(problem.objective)
    tests = [predicate(t) for t in problem.constraints]
    test, charges, cap = tests[0] if tests else ("(.truth true)", "(.atom (.truth true) 0)", 0)
    for item, extra, upper in tests[1:]:
        test = combine("and", test, item)
        charges = f"(.join {charges} {extra})"
        cap += upper
    model = f"⟨{cost}, {test}, {str(not ledger.minimize).lower()}⟩"
    return model, f"⟨{base}, {charges}⟩", base + cap


def model(ledger, layout, scale):
    return model_and_meter(ledger, layout, scale)[0]
