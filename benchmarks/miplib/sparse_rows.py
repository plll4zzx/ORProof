"""Local exact coefficient experiment. No production MPS acceptance or solving."""
from fractions import Fraction
from math import lcm
import re

from core.math import identity
from formal import kernel
from benchmarks.miplib.index import ROOT


def demand(ok, reason):
    if not ok:
        raise ValueError(reason)


def number(text):
    demand(re.fullmatch(r"-?[0-9]{1,16}(?:\.[0-9]{1,16})?", text), "fixed decimal")
    return Fraction(text)


def read(raw, *, continuous_lower=False):
    """Small whitespace MPS profile for statistics and arithmetic cross-checks."""
    lines = raw.decode("ascii").splitlines()
    demand(not any(re.match(r"^\* *(OBJ)?SENSE\b", s, re.I) for s in lines), "objective sense")
    records = iter(s for s in lines if s.strip() and not s.startswith("*"))
    title = next(records, "").split()
    demand(len(title) == 2 and title[0] == "NAME", "model name")
    demand(next(records, "").strip() == "ROWS", "rows")

    def until(header):
        for line in records:
            if not line.startswith(" "):
                demand(line.strip() == header, "expected "+header)
                return
            yield line.split()
        raise ValueError("missing "+header)

    rows, columns, bounds, rhs = {}, {}, {}, {}
    for kind, name in until("COLUMNS"):
        demand(kind in ("L", "G", "E", "N") and name not in rows, "row declaration")
        rows[name] = (kind, {})
    demand(sum(k == "N" for k, _ in rows.values()) == 1, "single objective")

    def pairs(tokens):
        demand(len(tokens) in (2, 4), "row/value pairs")
        for key, val in zip(tokens[::2], tokens[1::2]):
            demand(key in rows, "row reference")
            yield key, number(val)

    marked = False
    for name, *items in until("RHS"):
        if items[:1] == ["'MARKER'"]:
            demand(items[1:] == ["'INTEND'" if marked else "'INTORG'"], "marker")
            marked = not marked
            continue
        j, flag = columns.setdefault(name, (len(columns)+1, marked))
        demand(j == len(columns) and flag == marked, "column order")
        for key, value in pairs(items):
            demand(j not in rows[key][1], "duplicate coefficient")
            rows[key][1][j] = value
    demand(not marked, "missing INTEND")
    vector = group = None
    for name, *items in until("BOUNDS"):
        demand(vector in (None, name), "single RHS")
        vector = name
        for key, value in pairs(items):
            demand(key not in rhs, "duplicate RHS")
            rhs[key] = value
    for kind, key, name, val in until("ENDATA"):
        demand(group in (None, key) and name in columns and name not in bounds, "bound entry")
        group = key
        if continuous_lower and kind=="LO" and not columns[name][1]:
            number(val)  # Preserve the exact spelling in the profile, never shift an RHS.
        else:
            demand((kind, val) in (("UP", "1"), ("LI", "0")), "unsupported bound")
        bounds[name] = (kind, val)
    demand(next(records, None) is None, "after ENDATA")
    demand(all(name in bounds for name, (_, integral) in columns.items() if integral),
           "explicit integer bound record")
    for key, (_, terms) in rows.items():
        terms[0] = -rhs.get(key, 0)
    return columns, bounds, rows


def scale(terms):
    """Keep every column index, including coordinate zero for the offset."""
    s = lcm(*(x.denominator for x in terms.values()))
    return s, [(j, x.numerator, x.denominator, x.numerator * (s // x.denominator))
               for j, x in sorted(terms.items())]


def profile(raw, expected):
    columns, bounds, rows = read(raw)
    integers = {name for name, (_, flag) in columns.items() if flag}
    integers.update(name for name, (kind, _) in bounds.items() if kind == "LI")
    no_upper = sum(bounds[name][0] != "UP" for name in integers)
    nz = sum(j != 0 and a != 0 for k, terms in rows.values() if k != "N" for j, a in terms.items())
    actual = dict(variables=len(columns), binaries=len(integers)-no_upper, integers=no_upper,
                  continuous=len(columns)-len(integers), constraints=len(rows)-1, nonzeros=nz)
    demand(all(expected[key] == value for key, value in actual.items()), "source dimensions")
    forms = [(key, kind, *scale(terms)) for key, (kind, terms) in rows.items()]
    proofs = [(s, terms) for _, _, s, terms in forms if s != 1]
    digest = identity("sparse.homogeneous", [list(columns.items()), bounds, forms])
    return dict(**actual, explicit_upper_missing=len(columns)-sum(k == "UP" for k, _ in bounds.values()),
                scaled_forms=len(proofs), max_scale=max(s for _, _, s, _ in forms),
                fractional_entries=sum(d != 1 for _, _, _, terms in forms for _, _, d, _ in terms),
                projection=digest), proofs


def audit(proofs):
    """Only integer literals enter the generated Lean declarations."""
    version = kernel.build(kernel.ROOT)
    library = (ROOT/"library/p7/SparseScale.lean").read_text(encoding="utf8")
    ns = "ORProof.SparseScale."
    names = [ns+k for k in ("exactValue", "order", "equal", "residual", "integral")]
    code = [library, "open ORProof.SparseScale"]
    for idx, (s, terms) in enumerate(proofs):
        demand(type(s) is int and all(len(t) == 4 and all(type(x) is int for x in t)
                                      for t in terms), "integer literals")
        name = "cert"+str(idx)
        row = "["+",".join(f"({j},{n},{d},{a})" for j, n, d, a in terms)+"]"
        code.append(f"theorem {name} : checks ({s}) {row} = true := by decide +kernel")
        names.append(name)
    source = "\n".join(code+[f"run_cmd ORProof.audit `{name}" for name in names])+"\n"
    status, axioms, log = kernel.audited_module(kernel.ROOT, source, names)
    if status != "accepted":
        raise RuntimeError(status+" "+log[:600])
    return dict(toolchain=version, library=kernel.digest(library), module=kernel.digest(source),
                axioms=axioms, checked_nonunit=len(proofs))
