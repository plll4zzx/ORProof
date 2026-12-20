"""Two normal periods, no purchases. Compile confirmed rules independently of proposed rows."""
from copy import deepcopy
from dataclasses import asdict
from itertools import combinations_with_replacement, product
from math import comb, prod

from core.math import fields, identity
from core.revision import require
from library.allocation.data import ROLES, snapshot
from library.allocation.model import original

SCHEMA = "orproof.allocation.two-periods.v1"


def _expect(ok, path, wanted, actual):
    require(ok, "E_PROJECTION", path, wanted, actual)


def _rows(s):
    """One integer per order records first-period delivery; the rest is its complement."""
    n = len(s.orders)
    capacities = [dict(rule="capacity_first", coefficients=[1]*n, sense="le", rhs=s.capacity[0]),
                  dict(rule="capacity_second", coefficients=[1]*n, sense="ge", rhs=s.total-s.capacity[1])]
    groups = dict(capacity=capacities, deadline=[], lock=[])
    for i, quantity in enumerate(s.demand):
        coeffs = [int(k == i) for k in range(n)]
        for j in (0, 1):
            if not s.allowed(i, j):
                groups["deadline"].append(dict(rule=f"deadline_{i}_{j}", coefficients=coeffs,
                                                sense="le" if j == 0 else "ge", rhs=0 if j == 0 else quantity))
            if s.locked[i][j]:
                amount = s.locked[i][j]
                groups["lock"].append(dict(rule=f"lock_{i}_{j}", coefficients=coeffs,
                                            sense="ge" if j == 0 else "le", rhs=amount if j == 0 else quantity-amount))
    return groups


def recover(s, point):
    return tuple(v for name, amount in zip(s.orders, s.demand)
                 for v in (point[name], amount-point[name], *([0]*(len(s.buckets)-2))))


def project(spec, binding):
    fields(binding, "/transforms/0", ("schema", "purpose", "base", "revision", "rules", "scenarios"))
    _expect(binding["schema"] == SCHEMA and binding["purpose"] == "common_feasibility",
            "/transforms/0", SCHEMA, "unsupported transform or purpose")
    base = snapshot(spec, binding["base"])
    _expect(spec["revision"] == binding["revision"], "/revision", binding["revision"], spec["revision"])
    _expect(spec["provenance"]["kind"] == "synthetic" and base.authorization == "synthetic",
            "/provenance", "synthetic scenarios only", "other")
    _expect(len(base.buckets) >= 2 and base.shifts[0] < base.shifts[1] and
            base.purchase_limits[:2] == (0, 0) and all(base.purchase_limits[2:]),
            "/buckets", "two ordered normal periods then purchase buckets", "outside profile")
    _expect(len(base.orders) <= 12 and len(base.buckets) <= 16 and max(base.demand) <= 4095,
            "/orders", "bounded projection", "oversized")
    _expect(not any(any(row[2:]) for row in base.locked), "/locked",
            "no commitments in excluded purchase buckets", "purchase lock")
    fields(binding["rules"], "/transforms/0/rules", ROLES)
    for role, rule in zip(ROLES, base.rules):
        expected = dict(key=rule.key, revision=rule.revision, digest=identity("rule", asdict(rule)))
        _expect(rule.approval == "synthetic" and binding["rules"][role] == expected,
                "/rules/"+role, expected, binding["rules"][role])
    cases = binding["scenarios"]
    _expect(type(cases) is list and 0 < len(cases) <= 64, "/scenarios", "1..64 cases", "invalid")
    total = prod(comb(q+len(base.buckets)-1, len(base.buckets)-1) for q in base.demand)
    require(total*len(cases) <= 100000, "E_BUDGET", "/scenarios", "100000 source evaluations", total*len(cases))
    roots, scenarios, snapshots, sources = {}, [], {}, {}
    for i, entry in enumerate(cases):
        loc = f"/transforms/0/scenarios/{i}"
        fields(entry, loc, ("name", "capacity"))
        name, cap = entry["name"], entry["capacity"]
        _expect(type(name) is str and name.isascii() and name.isidentifier() and
                name not in spec["scenarios"] and name not in roots, loc+"/name", "fresh case", name)
        _expect(type(cap) is list and len(cap) == 2, loc+"/capacity", "two normal capacities", cap)
        fixture = deepcopy(spec)
        fixture["scenarios"][name] = dict(spec["scenarios"][base.name],
                                           capacity=cap+[0]*(len(base.buckets)-2))
        snap = snapshot(fixture, name)
        root = original(snap)
        groups = _rows(snap)
        rows = [row for group in groups.values() for row in group]
        scenarios.append(dict(name=name, rows=rows))
        roots[name] = root
        snapshots[name] = dict(id=snap.id, root=root.id, capacity=loc+"/capacity",
                               source="/scenarios/"+base.name, provenance="/provenance")
        for role, clause in zip(ROLES, root.clauses):
            rule = clause.rule
            mode = {"delivery": "complement", "procurement": "zero_purchase",
                    "objective": "outside_feasibility"}.get(role, "rows_or_domain")
            sources[f"{name}/{role}"] = dict(
                scenario=name, role=role, rule=asdict(rule), source="/rules/"+rule.key,
                original_terms=list(clause.original_terms), fields=list(clause.data_fields),
                units={k: spec["units"][k] for k in clause.data_fields if k in spec["units"]},
                mode=mode, rows=[v["rule"] for v in groups.get(role, [])])
    problem = dict(schema="orproof.fixed.v1", unit=spec["units"]["demand"], quantifier="fixed_all",
                   coverage="complete", guarantee="optimal", variables=[
                       dict(name=k, lo=0, hi=q) for k, q in zip(base.orders, base.demand)],
                   scenarios=scenarios, direction="minimize", objective=[0]*len(base.orders), constant=0)
    return problem, base, roots, dict(snapshots=snapshots, clauses=sources, source_points=total,
                                    source_units=spec["units"], purpose=binding["purpose"],
                                    order=list(base.orders), buckets=list(base.buckets), publication="withheld")


def crosscheck(base, roots, fixed, summary):
    """Check every original row composition, including those using forbidden purchases."""
    def options(amount):
        for cuts in combinations_with_replacement(range(amount+1), len(base.buckets)-1):
            yield tuple(b-a for a, b in zip((0, *cuts), (*cuts, amount)))

    individual = {name: 0 for name in roots}
    common = seen = 0
    groups = tuple(fixed.links)
    for allocation in product(*(options(q) for q in base.demand)):
        seen += 1
        flat = sum(allocation, ())
        point = dict(zip(base.orders, (r[0] for r in allocation)))
        represented = flat == recover(base, point)
        flags = fixed.instance.evaluate(point).constraints
        pos, holds = 0, True
        for name, clauses in groups:
            actual = roots[name].evaluate({"x": flat})["feasible"]
            expected = represented and all(flags[pos:pos+len(clauses)])
            pos += len(clauses)
            _expect(actual == expected, "/projection/"+name, "matching original decision", list(flat))
            individual[name] += actual
            holds &= actual
        common += holds
    _expect((individual, common) == (summary["by_scenario"], summary["feasible"]),
            "/projection/common", "identical counts", common)
    return dict(method="exhaustive_original_domain", checked=seen, individual=individual, common=common)
