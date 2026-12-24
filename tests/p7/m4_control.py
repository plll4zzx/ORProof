"""Untrusted ORProof feedback driver for fixed decisions. Only Lean closes the host goal."""
from hashlib import sha256
from itertools import product
from math import gcd, prod
from time import monotonic

from core import backends, semantics
from core.analysis import declare_analysis
from core.contracts import declare_contract
from core.math import fields, identity, load, loads, scalar
from core.problem import declare
from core.program import lower, replay, run
from frontends.program_text import parse
from tests.p7 import m4_transfer
from tests.p7.m4_symbolic import encode
from tests.p7.research_matrix import check
from tests.p7.unweighted import ROOT

SOURCE = ROOT/"examples/p7/control"


def family(model):
    """Keep historical keys. For large boxes forget column alignment between rows.

    A collision can exclude a distinct task, never admit a column permutation.
    """
    vs = model["variables"]
    if len(vs) <= 6:
        return m4_transfer.family(model)
    bounds = [(v["lo"], v["hi"]) for v in vs]
    rows = set()
    for scenario in model["scenarios"]:
        for r in scenario["rows"]:
            a, b = r["coefficients"], r["rhs"]
            d = (gcd(*a, b) or 1) * (1 if r["sense"] == "le" else -1)
            rows.add((b//d, tuple(sorted((box, c//d) for box, c in zip(bounds, a, strict=True)))))
    return identity("m4.wide.family.v1", sorted(rows))


def admit(raw, digest, seen):
    check(sha256(raw).hexdigest() == digest, "commitment_mismatch")
    check(len(raw) <= 65536, "input_size")
    task = loads(raw.decode("ascii"))
    fields(task, "", ("model", "ratio"))
    model = task["model"]
    semantics.lower_witness(encode(model))
    factor = scalar("Rat", task["ratio"], "/ratio")
    check(model["direction"] == "minimize" and factor >= 1, "unsupported guarantee")
    key = family(model)
    check(key not in seen, "prior_exposure")
    seen.add(key)
    return model, factor, key


def compile_policy(source):
    params = dict(n="Nat", loaded="Nat", hits=["Vec", "n", "Nat"],
                  gaps=["Vec", "n", "Nat"], costs=["Vec", "n", "Int"])
    problem = declare(dict(schema="orproof.problem.v1", params=params, assumptions=[],
                           decisions=dict(move=dict(type="Nat", domain=[0, 65])),
                           constraints=[["<=", "move", ["+", "n", 1]]],
                           direction="minimize", objective="move"))
    contract = declare_contract(problem, load(ROOT/"examples/contracts/family_feasible.json"))
    analysis = load(ROOT/"examples/analysis/offline.json")
    analysis["computation"]["observations"] = {
        k:dict(when="start", granularity="whole", provenance="input") for k in params}
    return lower(problem, parse(source)[0]), declare_analysis(contract, analysis)


def step(policy, data):
    program, task = policy
    instance = task.contract.problem.bind(data)
    record = run(program, task, instance)
    check(record["status"] == "execution_checked", str(record.get("diagnostic", record["status"])))
    replay(program, task, instance, record)
    return dict(data=data, record=record, move=record["output"]["point"]["move"])


def feedback(model, point):
    failed, cost = semantics.source_value(model, point)
    names = [s["name"] for s in model["scenarios"]]
    groups = [[abs(r["lhs"]-r["rhs"]) for r in failed if r["scenario"] == k] for k in names]
    return dict(n=len(groups), loaded=0, hits=list(map(len, groups)), gaps=list(map(sum, groups)),
                costs=[cost]*len(groups))


def propose(model, policy, budget_ms=10000):
    """Dispatch requests only. The .orp transition selects stop, scan or scenario."""
    deadline = monotonic()+budget_ms/1000
    point = [v["lo"] if c >= 0 else v["hi"]
             for c, v in zip(model["objective"], model["variables"], strict=True)]
    scenarios, active, history, calls = model["scenarios"], [], [], []
    for _ in range(len(scenarios)+1):
        data = feedback(model, point)
        history.append(dict(active=[s["name"] for s in active], point=point, cost=data["costs"][0]))
        calls.append(step(policy, data))
        move = calls[-1]["move"]
        if move == 0:
            return history, calls
        if move == 1:
            calls[-1]["query"] = point
            axes = [range(v["lo"], v["hi"]+1) for v in model["variables"]]
            check(prod(map(len, axes)) <= 64, "scan_budget")
            points = list(map(list, product(*axes)))
            table = [semantics.source_value(model, x) for x in points]
            data = dict(n=len(table), loaded=1, hits=[len(f) for f,c in table],
                        gaps=[sum(abs(r["lhs"]-r["rhs"]) for r in f) for f,c in table],
                        costs=[c for f,c in table])
            calls.append(step(policy, data))
            pick = calls[-1]["move"]-2
            check(0 <= pick < len(points), "missing scan result")
            history[-1].update(point=points[pick], cost=data["costs"][pick])
            return history, calls
        added = scenarios[move-2]
        check(added not in active, "repeated scenario")
        active.insert(0, added)
        ir = semantics.lower_witness(encode(dict(model, scenarios=active)))
        ms = int((deadline-monotonic())*1000)
        check(ms > 0, "proposal timeout")
        reply = backends.solve(ir.instance, unit=ir.unit, dual=False, timeout_ms=ms)
        answer = backends.audit(ir.instance, reply, unit=ir.unit)
        check(answer["point"] is not None, "no candidate")
        point = [answer["point"][k] for k in ir.order]
    raise ValueError("revision budget")


def generate(model, factor, policy, history, calls, tactic="omega"):
    from tests.p7 import m4_codegen, m4_scale, m4_symbolic
    if len(model["variables"]) <= 6:
        host = "input"
        source, names = m4_symbolic.render(model, factor, history, tactic)
    else:
        host = "host0"
        last = history[-1]
        prices = m4_scale.prices(model, last["point"], last["cost"], "cooperative", {})
        source, names = m4_scale.render([model], [dict(last, prices=prices)])
        extra, cuts = m4_codegen.wide_cuts(model, history)
        source += extra
        names.extend(cuts)
    for code, labels in (m4_codegen.execution(policy[0], calls),
                         m4_codegen.link(host, model, history, calls)):
        source += code
        names.extend(labels)
    return source, names
