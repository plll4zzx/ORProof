"""Synthetic scale experiment. Only the existing Lean gate can accept a solution."""
from copy import deepcopy
from math import lcm
from random import Random
import time

from core import backends, semantics
from core.analysis.linear import Branch, Row
from core.backends import discrete
from core.knowledge import Catalog
from core.math import load, scalar
from core.synthesis.methods import combine
from formal import kernel
from formal.semantics import _literal
from tests.p7.m4_symbolic import encode
from tests.p7.research_matrix import check
from tests.p7.unweighted import ROOT

ARMS = ("original", "reformulated", "cooperative", "no_reformulation", "no_lookup", "no_reuse")
CLOCK = time.monotonic_ns


def draw(n, seed, width=100000):
    rng = Random(f"m49/{n}/{seed}")
    vs = [dict(name=f"x{i}", lo=0, hi=width if i else 0) for i in range(n)]
    axes = list(range(1, n))
    rng.shuffle(axes)
    costs = rng.sample(range(1, 4*n), n)
    rows, extra = [], []
    span = (3, 4, 6)[seed % 3]
    for i in range(0, n-1, span):
        group = axes[i:i+span]
        a = [int(j in group) for j in range(n)]
        a[0] = -rng.randint(1, 3)
        b = rng.randint(1, width-1)
        rows.append(dict(rule=f"d{i}", coefficients=a, sense="ge", rhs=b))
        # Tighten the feasible region without assuming that the old point survives.
        extra.append(dict(rule=f"c{i}", coefficients=a, sense="le", rhs=rng.randint(b+1, width)))
    base = dict(schema="orproof.fixed.v1", unit="cost", quantifier="fixed_all",
                coverage="complete", guarantee="feasible", direction="minimize",
                variables=vs, objective=costs, constant=0, scenarios=[dict(name="base", rows=rows)])
    revised = deepcopy(base)
    revised["scenarios"].append(dict(name="change", rows=extra))
    return [base, revised]


def parts(model, arm):
    """Substitute fixed columns, then factor the row/column incidence graph."""
    check(arm in ARMS, "unknown arm")
    vs = model["variables"]
    if arm == "original":
        return {}, [(list(range(len(vs))), model)]
    fixed = {i:v["lo"] for i, v in enumerate(vs) if v["lo"] == v["hi"]
             and arm != "no_reformulation"}
    free = sorted(set(range(len(vs))) - fixed.keys())
    groups = [set(free)] if arm == "reformulated" else [{i} for i in free]
    rows = []
    for scenario in model["scenarios"]:
        for row in scenario["rows"]:
            a = row["coefficients"]
            support = {i for i in free if a[i]}
            rhs = row["rhs"] - sum(a[i]*v for i, v in fixed.items())
            check(support, "constant constraint")
            merged = set().union(*(g for g in groups if g & support))
            groups = [g for g in groups if not g & support] + [merged]
            rows.append((support, dict(row, rhs=rhs, rule=f"r{len(rows)}")))
    blocks = []
    for group in sorted(groups, key=min):
        order = sorted(group)
        local = [dict(row, coefficients=[row["coefficients"][i] for i in order])
                 for support, row in rows if support <= group]
        blocks.append((order, dict(model, variables=[vs[i] for i in order], constant=0,
                                   objective=[model["objective"][i] for i in order],
                                   scenarios=[dict(name="local", rows=local)])))
    return fixed, blocks


def solve(model, arm, stats):
    start = CLOCK()
    fixed, blocks = parts(model, arm)
    stats.update(parts=len(blocks), eliminated=len(fixed), transform_ns=CLOCK()-start)
    point = [fixed.get(i) for i in range(len(model["variables"]))]
    for order, block in blocks:
        raw = encode(block)
        stats["block_bytes"] += len(raw)
        ir = semantics.lower_witness(raw)
        reply = backends.solve(ir.instance, dual=False, unit=ir.unit)
        answer = backends.audit(ir.instance, reply, unit=ir.unit)
        check(answer["point"] is not None, "no local solution")
        for i, name in zip(order, ir.order, strict=True):
            point[i] = answer["point"][name]
    failed, cost = semantics.source_value(model, point)
    check(not failed, "infeasible recovery")
    return point, cost


def retrieve(lp, ir, point, value):
    """Ask the frozen method catalog for a combination of tight LP rows."""
    axes = tuple(v["name"] for v in lp.mapping["columns"])
    assignment = dict(zip(ir.order, point, strict=True))
    shifted = {v["name"]:assignment[v["name"]] - scalar("Rat", v["shift"], "/shift")
               for v in lp.mapping["columns"]}
    rows = []
    for i, (a, b, origin) in enumerate(zip(lp.lp.matrix, lp.lp.rhs, lp.mapping["rows"], strict=True)):
        row = Row.make(f"r{i}", dict(zip(axes, a)), -b, origin)
        if not row.evaluate(shifted) and origin["path"].startswith("/constraints/"):
            rows.append(row)
    for i, key in enumerate(axes):
        if not shifted[key]:
            rows.append(Row.make(f"lo{i}", {key:1}, 0, lp.mapping["columns"][i]))
    goal = Row.make("gap", dict(zip(axes, lp.lp.costs)), lp.lp.offset-value, dict(point=point))
    branch = Branch("tight", axes, tuple(rows), goal)
    catalog = Catalog(load(ROOT/"library/methods.json"))
    run = combine(catalog, ir.id, ir.instance.id, lp.id, branch, [r.name for r in rows])
    if run["proposal"] is None:
        return None
    branch.check(lp.id, run["proposal"])
    return run["proposal"]["multipliers"]


def prices(model, point, cost, arm, stats):
    ir = semantics.lower_witness(encode(model))
    lp = discrete.prepare(ir.instance)
    count = sum(len(s["rows"]) for s in model["scenarios"])
    check([r["path"] for r in lp.mapping["rows"][:count]] ==
          [f"/constraints/{i}" for i in range(count)], "row mapping")
    start = CLOCK()
    proposal = None if arm == "no_lookup" else retrieve(lp, ir, point, cost)
    stats.update(lookup_ns=CLOCK()-start, method="combine_rows@1" if proposal else "lp_dual")
    if proposal:
        raw = [proposal.get(f"r{i}", 0) for i in range(count)]
    else:
        import z3
        info, dual = discrete._run(z3, lp, True, time.perf_counter_ns()+10000000000)
        check(dual is not None, info["status"])
        raw = dual[:count]
    weights = [scalar("Rat", w, "/price") for w in raw]
    scale = lcm(*(w.denominator for w in weights))
    return scale, [int(w*scale) for w in weights]


def render(models, results):
    lines = ["import ORProof.Gap", "import ORProof.SymbolicMap", "open ORProof Semantics",
             "set_option maxHeartbeats 10000000", "set_option maxRecDepth 10000"]
    names = []
    for i, (model, result) in enumerate(zip(models, results, strict=True)):
        t = f"host{i}"
        point, cost = result["point"], result["cost"]
        lines.append(f"def {t} : Task := readTask {_literal(encode(model).decode())}")
        names.extend([f"lower{i}", f"optimal{i}"])
        if result["prices"] is None:
            check(i == 1, "no prior lower bound")
            proof = "reuseLower host0 host1 _ rfl (by decide +kernel) rfl rfl lower0"
        else:
            d, w = result["prices"]
            proof = (f"SymbolicMap.bound {t} {d} {cost} {w} (by decide +kernel) "
                     "(by decide +kernel) (by decide +kernel)")
        lines.extend([f"theorem lower{i} : Transform.Bound (minimum {t}) {cost} := {proof}",
                      f"theorem optimal{i} : Gap.Ratio {t} {point} 1 1 := by",
                      f"  apply Gap.close {t} {point} {cost} {cost} 1 1 rfl (by decide) (by decide)",
                      f"  · exact ⟨⟨by change valid {t} = true; decide +kernel, by simp [{t}, inside], "
                      "by decide +kernel⟩, by decide +kernel⟩",
                      f"  · exact ⟨by decide, lower{i}⟩", "  · decide"])
    lines.extend(f"run_cmd ORProof.audit `{name}" for name in names)
    return "\n".join(lines)+"\n", names


def research(models, arm, start, emit):
    results, metrics = [], []
    for i, model in enumerate(models):
        s = dict(block_bytes=0)
        metrics.append(s)
        before = CLOCK()
        with discrete.observe_solves() as calls:
            point, cost = solve(model, arm, s)
            s.update(feasible_ns=CLOCK()-start, propose_ns=CLOCK()-before, cost=cost)
            emit(dict(phase="feasible", metrics=metrics))
            before = CLOCK()
            if i and arm != "no_reuse" and results[0]["cost"] == cost:
                weights = None
                s.update(method="reuseLower", lookup_ns=0)
            else:
                weights = prices(model, point, cost, arm, s)
            s.update(certificate_ns=CLOCK()-before, calls=sum(r["calls"] for r in calls),
                     backend_build_ns=sum(r["build_ns"] for r in calls),
                     backend_solve_ns=sum(r["solve_ns"] for r in calls))
        results.append(dict(point=point, cost=cost, prices=weights))
    before = CLOCK()
    source, names = render(models, results)
    generation = CLOCK()-before
    emit(dict(phase="generated", metrics=metrics, results=results, generation_ns=generation))
    before = CLOCK()
    status, axioms, log = kernel.audited_module(kernel.ROOT, source, names)
    emit(dict(phase="checked", metrics=metrics, results=results, generation_ns=generation,
              audit_ns=CLOCK()-before, proof=kernel.digest(source), axioms=axioms,
              status=status, log=log))
