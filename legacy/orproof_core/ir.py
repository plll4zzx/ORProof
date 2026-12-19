"""Closed, typed expression IR for algorithm programs. No user code is executed."""
import ast
import keyword
import operator
from dataclasses import dataclass
from typing import Tuple

from .model import need

ALGORITHM = "orproof.algorithm.v1"
INT, BOOL, VECTOR = "Int", "Bool", "Vector[Int]"

# (token, argument types, result type, scalar interpreter)
BINARY = {
    ast.Add: ("+", INT, INT, operator.add),
    ast.Sub: ("-", INT, INT, operator.sub),
    ast.Mult: ("*", INT, INT, operator.mul),
    ast.Lt: ("<", INT, BOOL, operator.lt),
    ast.LtE: ("<=", INT, BOOL, operator.le),
    ast.Gt: (">", INT, BOOL, operator.gt),
    ast.GtE: (">=", INT, BOOL, operator.ge),
    ast.Eq: ("==", INT, BOOL, operator.eq),
    ast.NotEq: ("!=", INT, BOOL, operator.ne),
}
OPS = {token: fn for token, _, _, fn in BINARY.values()}
FUNCTIONS = {
    "put": ((VECTOR, INT, INT), VECTOR),
    "fill": ((INT, INT), VECTOR),
    "len": ((VECTOR,), INT),
    "sum": ((VECTOR,), INT),
    "prefix_sum": ((VECTOR, INT), INT),
    "between": ((VECTOR, INT, INT), BOOL),
    "dot": ((VECTOR, VECTOR), INT),
    "min": ((INT, INT), INT),
    "max": ((INT, INT), INT),
    "abs": ((INT,), INT),
}


def identifier(name):
    return (
        type(name) is str and name.isascii() and name.isidentifier() and not keyword.iskeyword(name)
    )


def value_type(x):
    return {int: INT, bool: BOOL, tuple: VECTOR}[type(x)]


@dataclass(frozen=True)
class Expr:
    op: str
    sort: str
    args: Tuple["Expr", ...] = ()
    value: object = None

    def text(self):
        if self.op in ("var", "literal"):
            return str(self.value)
        a = [x.text() for x in self.args]
        if self.op in OPS or self.op in ("and", "or"):
            return "(" + (" " + self.op + " ").join(a) + ")"
        if self.op == "index":
            return f"{a[0]}[{a[1]}]"
        if self.op == "ite":
            return f"({a[1]} if {a[0]} else {a[2]})"
        if self.op == "vector":
            return "[" + ", ".join(a) + "]"
        return f"{self.op}(" + ", ".join(a) + ")"

    def replace(self, bindings):
        # Simultaneous substitution. A replacement already refers to the old state.
        if self.op == "var":
            return bindings.get(self.value, self)
        return Expr(self.op, self.sort, tuple(a.replace(bindings) for a in self.args), self.value)


def literal(x):
    return Expr("literal", value_type(x), value=x)


def variable(name, sort):
    return Expr("var", sort, value=name)


def parse(source, env, path, expected=None):
    """Only names from the current lexical environment may be referenced."""

    def visit(n):
        if isinstance(n, ast.Name):
            need(n.id in env, f"unbound name {n.id}")
            return env[n.id]
        if isinstance(n, ast.Constant) and type(n.value) in (bool, int):
            return literal(n.value)
        if isinstance(n, ast.List):
            items = tuple(visit(x) for x in n.elts)
            need(all(x.sort == INT for x in items), "expected integer vector")
            return Expr("vector", VECTOR, items)
        if isinstance(n, ast.Subscript):
            v, i = visit(n.value), visit(n.slice)
            need(v.sort == VECTOR and i.sort == INT, "expected vector and integer index")
            return Expr("index", INT, (v, i))
        if isinstance(n, ast.UnaryOp):
            a = visit(n.operand)
            if isinstance(n.op, ast.Not) and a.sort == BOOL:
                return Expr("not", BOOL, (a,))
            if isinstance(n.op, ast.USub) and a.sort == INT:
                return Expr("-", INT, (literal(0), a))
        if isinstance(n, (ast.Compare, ast.BinOp)):
            if isinstance(n, ast.Compare):
                need(len(n.ops) == 1, "use 'and' for multiple comparisons")
                op, rhs = n.ops[0], n.comparators[0]
            else:
                op, rhs = n.op, n.right
            need(type(op) in BINARY, "unsupported operator")
            name, sort, out, _ = BINARY[type(op)]
            a, b = visit(n.left), visit(rhs)
            need(a.sort == b.sort == sort, f"{name} requires two {sort} operands")
            return Expr(name, out, (a, b))
        if isinstance(n, ast.BoolOp):
            args = tuple(visit(v) for v in n.values)
            need(all(v.sort == BOOL for v in args), "expected boolean operands")
            return Expr("and" if isinstance(n.op, ast.And) else "or", BOOL, args)
        if isinstance(n, ast.IfExp):
            cond, a, b = visit(n.test), visit(n.body), visit(n.orelse)
            need(cond.sort == BOOL and a.sort == b.sort, "invalid conditional")
            return Expr("ite", a.sort, (cond, a, b))
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name):
            fn = n.func.id
            need(fn in FUNCTIONS and not n.keywords, f"unsupported function {fn}")
            types, out = FUNCTIONS[fn]
            args = tuple(visit(v) for v in n.args)
            need(tuple(v.sort for v in args) == types, f"{fn} expects {types}")
            return Expr(fn, out, args)
        raise ValueError("unsupported expression " + type(n).__name__)

    try:
        if type(source) in (int, bool):
            result = literal(source)
        else:
            need(type(source) is str, "expected expression string, integer or boolean")
            result = visit(ast.parse(source, mode="eval").body)
        need(expected is None or result.sort == expected, f"expected {expected}, got {result.sort}")
        return result
    except (ValueError, SyntaxError) as error:
        raise ValueError(f"E_TYPE {path}: {error}") from error


def evaluate(term, env, model):
    """Interpret a term in one snapshot. Vectors are immutable tuples."""

    def ev(x):
        return evaluate(x, env, model)

    op = term.op
    if op == "literal":
        return term.value
    if op == "var":
        return env[term.value]
    if op == "and":
        return all(ev(x) for x in term.args)
    if op == "or":
        return any(ev(x) for x in term.args)
    if op == "ite":
        return ev(term.args[1] if ev(term.args[0]) else term.args[2])
    if op == "defined":
        try:
            ev(term.args[0])
            return True
        except ValueError:
            return False
    args = tuple(ev(x) for x in term.args)
    if op in OPS:
        return OPS[op](*args)
    if op == "not":
        return not args[0]
    if op == "vector":
        return args
    if op in ("index", "put"):
        v, i = args[:2]
        need(0 <= i < len(v), f"index {i} outside vector of length {len(v)}")
        return v[i] if op == "index" else v[:i] + (args[2],) + v[i + 1 :]
    if op == "fill":
        need(0 <= args[0] <= 1000000, "invalid vector size")
        return (args[1],) * args[0]
    if op == "dot":
        x, y = args
        need(len(x) == len(y), "different vector lengths")
        return sum(i * j for i, j in zip(x, y))
    if op == "prefix_sum":
        v, i = args
        need(0 <= i <= len(v), "invalid prefix length")
        return sum(v[:i])
    if op == "between":
        v, lo, hi = args
        return all(lo <= item <= hi for item in v)
    if op in ("min", "max", "abs", "sum", "len"):
        return {"min": min, "max": max, "abs": abs, "sum": sum, "len": len}[op](*args)
    if op in ("feasible", "cost"):
        plan = args[0]
        try:
            need(len(plan) == len(model.box), "wrong result length")
            value = model.sign * model.value(dict(zip(model.box, plan)))
        except ValueError:
            if op == "feasible":
                return False
            raise
        return True if op == "feasible" else value
    raise ValueError(f"unknown IR node {op}")
