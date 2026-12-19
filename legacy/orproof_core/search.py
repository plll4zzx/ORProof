"""Exact one-parameter affine envelopes and finite policy ranking."""
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product

from .contracts import fields, rational
from .model import need


@dataclass(frozen=True)
class Line:
    name: str
    intercept: Fraction
    slope: Fraction

    @classmethod
    def parse(cls, obj):
        fields(obj, "name intercept slope", "condition")
        need(type(obj["name"]) is str and obj["name"], "E_SCHEMA: missing condition name")
        return cls(obj["name"], rational(obj["intercept"]), rational(obj["slope"]))

    def at(self, x):
        return self.intercept + self.slope * x


def envelope(lines, target=None):
    """Minimize max_i(c_i + m_i*t) on [0,1], or intersect at fixed target."""
    need(lines, "E_CONDITIONS: empty envelope")
    if target is None:
        vertices = {Fraction(0), Fraction(1)}
        for a, b in combinations(lines, 2):
            if a.slope != b.slope:
                x = (a.intercept - b.intercept) / (b.slope - a.slope)
                if 0 <= x <= 1:
                    vertices.add(x)
        target = min(max(line.at(x) for line in lines) for x in vertices)
    lo, hi = Fraction(0), Fraction(1)
    for line in lines:
        delta = target - line.intercept
        if line.slope > 0:
            hi = min(hi, delta / line.slope)
        elif line.slope < 0:
            lo = max(lo, delta / line.slope)
        elif delta < 0:
            return target, None
    return target, (lo, hi) if lo <= hi else None


def choices(axes):
    """Cartesian product in declaration order. Ties keep the first policy."""
    for key, values in axes.items():
        need(
            type(values) is list
            and values
            and all(type(v) is str for v in values)
            and len(set(values)) == len(values),
            f"E_AXIS: invalid {key}",
        )
    for row in product(*axes.values()):
        yield dict(zip(axes, row))


def rank(candidates, evaluate):
    """The evaluator can reject a program before it is allowed to compete."""
    records = []
    winner = None
    for candidate in candidates:
        result = evaluate(candidate)
        record = {"policy": candidate, **result}
        records.append(record)
        if result["status"] == "eligible" and (winner is None or result["score"] < winner["score"]):
            winner = record
    return winner, records
