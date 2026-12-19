"""Exact linear elimination with checkable nonnegative-combination certificates."""
from fractions import Fraction as F

from .model import need


def combine(rows, weights):
    """Rows are coefficient maps, including a constant '1', with implicit RHS zero."""
    result = {}
    for name, scale in weights.items():
        need(name in rows and scale >= 0, "E_PROJECTION: invalid premise or multiplier")
        for x, c in rows[name].items():
            result[x] = result.get(x, 0) + scale * c
    return {x: v for x, v in result.items() if v}


def project(premises, eliminate):
    """Fourier-Motzkin projection. Each row retains its derivation from original rows."""
    rows = [(row, {name: F(1)}) for name, row in premises.items()]
    for x in eliminate:
        pos = [(r[x], w) for r, w in rows if r.get(x, 0) > 0]
        neg = [(-r[x], w) for r, w in rows if r.get(x, 0) < 0]
        rows = [(r, w) for r, w in rows if not r.get(x)]
        for a, upper in pos:
            for b, lower in neg:
                weights = combine({"u": upper, "l": lower}, {"u": F(1, a), "l": F(1, b)})
                row = combine(premises, weights)
                if row:
                    rows.append((row, weights))
    return rows


def verify_bound(premises, weights, line):
    expected = {"z": 1, "1": -line.intercept, "t": -line.slope}
    need(
        combine(premises, weights) == {k: v for k, v in expected.items() if v},
        "E_PROJECTION: linear combination does not prove bound",
    )
