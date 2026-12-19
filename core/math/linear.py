"""Exact witnesses for min k + c.z, A.z >= b, z >= 0."""
from dataclasses import dataclass
from fractions import Fraction

from .data import Diagnostic, canonical, fields, scalar


def vector(values, size, path):
    if type(values) is not list or len(values) != size:
        raise Diagnostic("E_DIMENSION", path, size, len(values) if type(values) is list else "not a vector")
    return tuple(scalar("Rat", value, f"{path}/{i}") for i, value in enumerate(values))


def dot(a, b):
    if len(a) != len(b):
        raise Diagnostic("E_DIMENSION", "/dot", len(a), len(b))
    return sum((x * y for x, y in zip(a, b)), Fraction(0))


@dataclass(frozen=True)
class LinearProgram:
    matrix: tuple
    rhs: tuple
    costs: tuple
    offset: Fraction

    def __post_init__(self):
        m, n = len(self.rhs), len(self.costs)
        if len(self.matrix) != m or any(len(row) != n for row in self.matrix):
            raise Diagnostic("E_DIMENSION", "/lp/A", [m, n], "inconsistent matrix")
        for row in (*self.matrix, self.rhs, self.costs, (self.offset,)):
            if any(type(x) not in (int, Fraction) for x in row):
                raise Diagnostic("E_EXACT", "/lp", "integer or exact fraction", "inexact coefficient")

    @classmethod
    def read(cls, raw):
        fields(raw, "/lp", ("A", "b", "c", "offset"))
        for key in ("A", "c"):
            if type(raw[key]) is not list:
                raise Diagnostic("E_TYPE", "/lp/" + key, "list", type(raw[key]).__name__)
        m, n = len(raw["A"]), len(raw["c"])
        return cls(tuple(vector(row, n, f"/lp/A/{i}") for i, row in enumerate(raw["A"])),
                   vector(raw["b"], m, "/lp/b"), vector(raw["c"], n, "/lp/c"),
                   scalar("Rat", raw["offset"], "/lp/offset"))

    def record(self):
        return dict(A=canonical(self.matrix), b=canonical(self.rhs), c=canonical(self.costs),
                    offset=canonical(self.offset))


@dataclass(frozen=True)
class Checked:
    primal: object
    dual: object
    upper: object
    lower: object
    slack: object

    def record(self):
        status = ("dual_feasible" if self.primal is None else "primal_feasible" if self.dual is None
                  else "optimal" if self.upper == self.lower else "bounded")
        return dict(status=status, lower=canonical(self.lower), upper=canonical(self.upper),
                    dual_slack=canonical(self.slack))


def check(lp, witness, *, need_dual=False, path="/witness"):
    """Neither a feasible primal point nor a reported solver status supplies a lower bound."""
    if type(witness) is not dict or not witness or not set(witness) <= {"primal", "dual"}:
        raise Diagnostic("E_WITNESS", path, "primal and/or dual vectors", "invalid fields")
    if need_dual and "dual" not in witness:
        raise Diagnostic("E_DUAL", path, "dual vector for bound transfer", "missing")
    m, n = len(lp.rhs), len(lp.costs)
    primal = dual = upper = lower = slack = None
    if "primal" in witness:
        primal = vector(witness["primal"], n, path + "/primal")
        if any(x < 0 for x in primal):
            raise Diagnostic("E_PRIMAL", path + "/primal", "nonnegative coordinates", canonical(primal))
        for i, (a, b) in enumerate(zip(lp.matrix, lp.rhs)):
            value = dot(a, primal)
            if value < b:
                raise Diagnostic("E_PRIMAL", f"{path}/primal/row/{i}", canonical(b), canonical(value))
        upper = lp.offset + dot(lp.costs, primal)
    if "dual" in witness:
        dual = vector(witness["dual"], m, path + "/dual")
        if any(y < 0 for y in dual):
            raise Diagnostic("E_DUAL", path + "/dual", "nonnegative multipliers", canonical(dual))
        slack = tuple(c - dot(tuple(row[j] for row in lp.matrix), dual) for j, c in enumerate(lp.costs))
        for j, value in enumerate(slack):
            if value < 0:
                raise Diagnostic("E_DUAL", f"{path}/dual/column/{j}", "nonnegative slack", canonical(value))
        lower = lp.offset + dot(lp.rhs, dual)
    if upper is not None and lower is not None and lower > upper:
        raise Diagnostic("E_CONFLICT", path, "weak duality", canonical([lower, upper]))
    return Checked(primal, dual, upper, lower, slack)
