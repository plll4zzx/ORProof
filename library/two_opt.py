"""Strict 2-opt descent, replayable neighborhood evidence and optional kernel audit."""
import argparse
from itertools import islice
import json
from math import isqrt
import sys

from core.contracts import check_exit, declare_contract
from core.math import Diagnostic, fields, identity, load
from core.problem import declare
from core.search.neighborhood import Reversals, scan, verify
from formal.indexed import require
from formal.reversal import verify as kernel

SCHEMA = "orproof.two-opt.v1"
REPORT = "orproof.two-opt-report.v1"
MOVES = Reversals("t", 1, True)
UNSAVED = object()


def tour_problem(n):
    """Compile a fixed-size directed cycle with city zero at the head."""
    require(type(n) is int and n > 0, "/n", "positive city count", n)

    def at(i):
        return ["at", "t", i]

    def edge(i, j):
        return ["at", "d", ["+", ["*", n, at(i)], at(j)]]

    distinct = [["or", ["<", at(i), at(j)], ["<", at(j), at(i)]] for i in range(n) for j in range(i)]
    return declare(dict(schema="orproof.problem.v1", params=dict(d=["Vec", n*n, "Nat"]),
                        decisions=dict(t=dict(type=["Vec", n, "Nat"], domain=[0, n-1])),
                        assumptions=[], constraints=[["==", at(0), 0], *distinct], direction="minimize",
                        objective=["+", ["sum", "i", n-1, edge("i", ["+", "i", 1])], edge(n-1, 0)]))


def _check(instance, contract, pricing):
    contract.require_instance(instance)
    data = dict(instance.parameters)
    require(set(data) == {"d"} and type(data["d"]) is tuple, "/data", "flattened distance matrix", instance.id)
    d = data["d"]
    n = isqrt(len(d))
    require(n*n == len(d) and instance.problem.id == tour_problem(n).id,
            "/problem", "anchored directed tour", instance.problem.id)
    require(contract.stop == "solution" and len(contract.guarantees) == 1
            and contract.guarantees[0].neighborhood == MOVES, "/contract", MOVES.key(), contract.id)
    if pricing not in ("full", "symmetric"):
        raise Diagnostic("E_MODE", "/pricing", ["full", "symmetric"], pricing)
    if pricing == "symmetric":
        for i in range(n):
            for j in range(i):
                if d[n*i+j] != d[n*j+i]:
                    raise Diagnostic("E_SYMMETRY", f"/d/{n*i+j}", d[n*j+i], d[n*i+j])
    return d, n


def _boundary(d, route, action):
    i, j = action
    n = len(route)
    a, u, v, b = route[i-1], route[i], route[j], route[(j+1) % n]
    return d[n*a+v] + d[n*u+b] - d[n*a+u] - d[n*v+b]


def improve(instance, contract, start, saved=UNSAVED, *, pricing="full", budget=100000, lean=True):
    d, n = _check(instance, contract, pricing)
    if type(budget) is not int or not 0 <= budget <= 100000:
        raise Diagnostic("E_BUDGET", "/budget", [0, 100000], budget)
    initial = instance.evaluate(start)
    if not initial.feasible:
        raise Diagnostic("E_FEASIBILITY", "/start", "feasible tour", start)
    scope = dict(contract=contract.id, instance=instance.id, start=identity("point", start),
                 neighborhood=MOVES.key(), pricing=pricing, budget=budget, unit="candidate_moves",
                 policy="best_lex.v1")
    if saved is not UNSAVED:
        fields(saved, "/certificate", ("schema", "scope", "rounds"))
        if saved["schema"] != SCHEMA or identity("scope", saved["scope"]) != identity("scope", scope):
            raise Diagnostic("E_SCOPE", "/certificate/scope", scope, saved["scope"])
        if type(saved["rounds"]) is not list:
            raise Diagnostic("E_TYPE", "/certificate/rounds", "list", "invalid")
    routes, actions, costs = [list(start["t"])], [], [initial.objective]
    rounds, used = [], 0
    while True:
        center = dict(t=routes[-1])
        remaining = budget-used
        complete = remaining >= MOVES.size(n)
        partial = None if complete else [list(a) for a in islice(MOVES.actions(n), remaining)]
        if saved is UNSAVED:
            cert = scan(instance, center, MOVES, partial, limit=remaining)
        else:
            index = len(rounds)
            if index >= len(saved["rounds"]):
                raise Diagnostic("E_COVERAGE", "/certificate/rounds", "final scan", index)
            old = saved["rounds"][index]
            fields(old, f"/rounds/{index}", ("scan", "chosen"))
            cert = old["scan"]
        audit = verify(instance, center, MOVES, cert, require_complete=complete, limit=remaining)
        if not complete and [r["action"] for r in cert["rows"]] != partial:
            raise Diagnostic("E_COVERAGE", "/sample", "lexicographic budget prefix", "changed")
        used += audit["checked"]
        if pricing == "symmetric":
            for row in cert["rows"]:
                delta = _boundary(d, routes[-1], row["action"])
                if delta != row["delta"]:
                    raise Diagnostic("E_DELTA", "/price", row["delta"], delta)
        best = min(audit["improving"], key=lambda r: (r["delta"], r["action"]), default=None)
        chosen = best["action"] if complete and best else None
        rounds.append(dict(scan=cert, chosen=chosen))
        if saved is not UNSAVED and identity("move", old["chosen"]) != identity("move", chosen):
            raise Diagnostic("E_ACTION", f"/rounds/{index}/chosen", chosen, old["chosen"])
        if chosen is None:
            break
        new = MOVES.apply(center, chosen)
        evaluation = instance.evaluate(new)
        if not evaluation.feasible or evaluation.objective >= costs[-1]:
            raise Diagnostic("E_IMPROVE", "/step", "strict feasible improvement", chosen)
        routes.append(new["t"])
        actions.append(chosen)
        costs.append(evaluation.objective)
    if saved is not UNSAVED and len(saved["rounds"]) != len(rounds):
        raise Diagnostic("E_COVERAGE", "/certificate/rounds", len(rounds), len(saved["rounds"]))
    result = dict(schema=REPORT, certificate=dict(schema=SCHEMA, scope=scope, rounds=rounds),
                  status="local_checked" if complete else "budget_exhausted", local=audit["local"],
                  point=center, costs=costs, moves=actions, evaluated=used, nonworse="proved",
                  global_optimality="open", trust="python_exact")
    if complete:
        output = dict(kind="solution", point=center, certificate=cert)
        result["exit"] = check_exit(contract, instance, output)
        result["output"] = output
    if lean:
        proof = kernel(d, routes, actions, costs, pricing == "symmetric", complete, budget=budget,
                       evaluated=used, last_scan=[row["action"] for row in cert["rows"]])
        result["kernel"] = proof
        if proof["status"] != "kernel_checked":
            result["status"] = "incomplete"
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--problem", default="examples/search/tour.json")
    parser.add_argument("--data", default="examples/search/distances.json")
    parser.add_argument("--start", default="examples/search/start.json")
    parser.add_argument("--contract", default="examples/search/two_opt.json")
    parser.add_argument("--pricing", choices=("full", "symmetric"), default="full")
    parser.add_argument("--budget", type=int, default=100000)
    parser.add_argument("--replay")
    parser.add_argument("--python-only", action="store_true")
    parser.add_argument("--exit-only", action="store_true")
    args = parser.parse_args()
    try:
        p = declare(load(args.problem))
        instance = p.bind(load(args.data))
        contract = declare_contract(p, load(args.contract), [instance])
        saved = load(args.replay) if args.replay else UNSAVED
        if type(saved) is dict and saved.get("schema") == REPORT:
            saved = saved.get("certificate")
        result = improve(instance, contract, load(args.start), saved, pricing=args.pricing,
                         budget=args.budget, lean=not args.python_only)
        if args.exit_only and result["status"] == "local_checked":
            result = result["output"]
    except Diagnostic as exc:
        result = dict(status="invalid", diagnostic=exc.record())
    except (OSError, UnicodeError, RecursionError) as exc:
        result = dict(status="invalid", diagnostic=dict(code="E_INPUT", reason=str(exc)))
    print(json.dumps(result, ensure_ascii=True, indent=2))
    return int(result.get("status") not in (None, "local_checked", "budget_exhausted")
               or args.exit_only and "kind" not in result)


if __name__ == "__main__":
    sys.exit(main())
