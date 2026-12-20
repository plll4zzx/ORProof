"""Checkable consequences of equality in a particular unrounded dual certificate."""
from fractions import Fraction
from math import lcm

from core.math import canonical, fields, identity, scalar
from core.synthesis.branch_policy import require
from core.synthesis.branch_search import choose
from core.transforms.symbolic import bound

SCHEMA = "orproof.face.v1"


def check(ok, path):
    require(ok, "E_FACE", path, "exact local equality evidence", "mismatch")


def _scope(model, leaf):
    # Binding to the named input and revision is added separately by the host.
    return identity(SCHEMA, [model["direction"], model["objective"], model["rows"],
                            leaf["intervals"], leaf["weights"], leaf["path"]])


def _origins(model, leaf):
    """Price row slacks and the residual at box ends. Constants are homogeneous column 0."""
    n = len(model["objective"])
    costs = [scalar("Rat", w, "/weights") for w in leaf["weights"]]
    d = lcm(*(w.denominator for w in costs))
    sign = 1 if model["direction"] == "minimize" else -1
    reduced = [sign*d*c for c in model["objective"]]
    atoms = []
    for i, ((a, sense, b), price) in enumerate(zip(model["rows"], costs)):
        if price:
            k = 1 if sense == "ge" else -1
            w = int(d*price)
            atoms.append(dict(source=["row", i], price=w, form=[-k*b]+[k*v for v in a]))
            reduced = [c-w*k*v for c, v in zip(reduced, a)]
    for j, (c, (lo, hi)) in enumerate(zip(reduced, leaf["intervals"])):
        # On a singleton, adding one copy of each opposite slack adds exactly zero.
        for tag, val, k in (("lo", lo, 1), ("hi", hi, -1)):
            w = max(0, k*c)+int(lo == hi)
            if w:
                form = [-k*val]+[k*int(i == j) for i in range(n)]
                atoms.append(dict(source=[tag, j], price=w, form=form))
    return atoms


def _integers(values):
    d = lcm(*(x.denominator for x in values))
    return [[i, int(v*d)] for i, v in enumerate(values) if v]


def derive(model, leaf):
    """Eliminate over Q while retaining the signed combination of the original slacks."""
    atoms = _origins(model, leaf)
    proof = dict(schema=SCHEMA, scope=_scope(model, leaf), atoms=atoms, basis=[], conflict=None)
    pivots = {}
    for i, atom in enumerate(atoms):
        row = list(map(Fraction, atom["form"]+[int(k == i) for k in range(len(atoms))]))
        for j, p in pivots.items():
            if row[j]:
                row = [a-row[j]*b for a, b in zip(row, p)]
        width = len(model["objective"])+1
        j = next((k for k in range(1, width) if row[k]), None)
        if j is None:
            if row[0]:
                proof["conflict"] = _integers([a/row[0] for a in row[width:]])
                return proof
            continue
        row = [a/row[j] for a in row]
        for k, p in pivots.items():
            if p[j]:
                pivots[k] = [a-p[j]*b for a, b in zip(p, row)]
        pivots[j] = row
    for j, row in sorted(pivots.items()):
        proof["basis"].append(dict(column=j-1, terms=_integers(row[width:])))
    return proof


def _audit_atoms(model, leaf, atoms):
    """Rebuild from the original bound, independently of the elimination and origin generator."""
    n = len(model["objective"])
    intervals, rows = leaf["intervals"], model["rows"]
    check(len(intervals) == n and all(lo <= hi for lo, hi in intervals), "/box")
    check(model["direction"] in ("minimize", "maximize") and
          all(len(a) == n and s in ("ge", "le") for a, s, _ in rows), "/model")
    q = dict(direction=model["direction"], objective=model["objective"], constant=0,
             scenarios=[dict(rows=[dict(coefficients=a, sense=s, rhs=b) for a, s, b in rows])],
             variables=[dict(lo=l, hi=h) for l, h in intervals])
    result = bound(q, leaf["weights"])
    d = result["denominator"] * (1 if model["direction"] == "minimize" else -1)
    gap = [-result["residual"]]+[d*v for v in model["objective"]]
    check(type(atoms) is list and len(atoms) <= len(rows)+2*n, "/atoms")
    seen = set()
    total = [0]*(n+1)
    for atom in atoms:
        fields(atom, "/atoms", ("source", "price", "form"))
        ref, k, form = atom["source"], atom["price"], atom["form"]
        check(type(k) is int and k > 0 and type(ref) is list and len(ref) == 2 and
              ref[0] in ("row", "lo", "hi") and type(ref[1]) is int and ref[1] >= 0 and
              tuple(ref) not in seen, "/atoms/source")
        seen.add(tuple(ref))
        tag, i = ref
        if tag == "row":
            check(i < len(rows) and result["weights"][i] == k, "/atoms/row")
            a, sense, b = rows[i]
            expected = [-b]+list(a) if sense == "ge" else [b]+[-v for v in a]
        else:
            check(i < n, "/atoms/box")
            expected = [0]*(n+1)
            expected[0], expected[i+1] = (-intervals[i][0], 1) if tag == "lo" else (intervals[i][1], -1)
        check(type(form) is list and all(type(v) is int for v in form) and form == expected, "/atoms/form")
        total = [a+k*b for a, b in zip(total, form)]
    check(all(not w or ("row", i) in seen for i, w in enumerate(result["weights"])), "/atoms/coverage")
    check(all(l != h or (("lo", i) in seen and ("hi", i) in seen)
              for i, (l, h) in enumerate(intervals)), "/atoms/singleton")
    check(total == gap, "/atoms/cost")
    return gap


def combine(atoms, terms, width):
    check(type(terms) is list and 1 <= len(terms) <= len(atoms), "/terms")
    total, last = [0]*width, -1
    for term in terms:
        check(type(term) is list and len(term) == 2 and all(type(v) is int for v in term), "/terms/index")
        i, k = term
        check(last < i < len(atoms) and k and k.bit_length() <= 8192, "/terms/coefficient")
        last = i
        total = [a+k*b for a, b in zip(total, atoms[i]["form"])]
    return total


def verify(model, leaf, proof):
    """Validate the span in both directions. No call to the elimination algorithm."""
    fields(proof, "/face", ("schema", "scope", "atoms", "basis", "conflict"))
    check(proof["schema"] == SCHEMA and proof["scope"] == _scope(model, leaf), "/scope")
    atoms = proof["atoms"]
    gap = _audit_atoms(model, leaf, atoms)
    width = len(gap)
    if proof["conflict"] is not None:
        row = combine(atoms, proof["conflict"], width)
        check(row[0] > 0 and not any(row[1:]) and proof["basis"] == [], "/conflict")
        return dict(status="inconsistent", gap=gap, fixed=[], rank=None)
    pivots = {}
    check(type(proof["basis"]) is list and len(proof["basis"]) < width, "/basis")
    for item in proof["basis"]:
        fields(item, "/basis", ("column", "terms"))
        j = item["column"]
        check(type(j) is int and 0 <= j < width-1 and j not in pivots, "/basis/column")
        row = combine(atoms, item["terms"], width)
        check(row[j+1] > 0, "/basis/pivot")
        pivots[j] = row
    fixed = []
    outside = False
    for j, row in pivots.items():
        check(not any(row[k+1] for k in pivots if k != j), "/basis/isolation")
        if sum(bool(x) for x in row[1:]) == 1:
            value = Fraction(-row[0], row[j+1])
            lo, hi = leaf["intervals"][j]
            outside |= not lo <= value <= hi
            fixed.append(dict(column=j, value=canonical(value)))
    # Every original row must be in the span, including the constant. Thus the
    # residual nonpivot columns really are free in this equality system.
    for atom in atoms:
        a = atom["form"]
        active = [(Fraction(a[j+1], row[j+1]), row) for j, row in pivots.items() if a[j+1]]
        check(all(sum(k*row[i] for k, row in active) == v for i, v in enumerate(a)), "/basis/span")
    values = {t["column"]: scalar("Rat", t["value"], "/value") for t in fixed}
    # A box or even a single inactive inequality can disprove contact. This is
    # not a general test for feasibility of the remaining free coordinates.
    for a, sense, rhs in model["rows"]:
        k = 1 if sense == "ge" else -1
        best = sum(k*c*values.get(j, hi if k*c > 0 else lo)
                   for j, (c, (lo, hi)) in enumerate(zip(a, leaf["intervals"])))
        outside |= best < k*rhs
    status = "outside" if outside else "unique" if len(pivots) == width-1 else "partial"
    return dict(status=status, gap=gap, fixed=fixed, rank=len(pivots))


def select(model, history):
    """Change only split ranking. Keep the original repair, budget and stopping decisions."""
    old = choose(model, "fractional", history)
    if not old or old["op"] != "apply" or old["edit"]["kind"] != "split":
        return old
    deficit = old["reason"]["deficit"]
    tried = [r["choice"]["edit"] for r in history]
    candidates = []
    for leaf in model["leaves"]:
        if not leaf["cuts"] or abs(leaf["current"]["value"]-leaf["needed"]["value"]) != deficit:
            continue
        proof = derive(model, leaf)
        report = verify(model, leaf, proof)
        if report["status"] not in ("partial", "unique"):
            continue
        values = {t["column"]: scalar("Rat", t["value"], "/value") for t in report["fixed"]}
        for j in leaf["cuts"]:
            if j not in values or values[j].denominator == 1:
                continue
            z = values[j]
            cut = z//1
            edit = dict(kind="split", path=leaf["path"], method="reuse", column=j, cut=cut)
            if edit in tried:
                continue
            distance = min(z-cut, cut+1-z)
            reason = dict(rule="forced_distance", deficit=deficit, current=leaf["current"],
                          needed=leaf["needed"], score=canonical(distance), equality=proof, analysis=report)
            candidates.append((distance, dict(op="apply", edit=edit, reason=reason)))
    return max(candidates, key=lambda c: c[0])[1] if candidates else old
