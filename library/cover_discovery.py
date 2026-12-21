"""Generate weighted-cover routes from a scoped guarantee, with no supplied solution."""
from collections import deque
from copy import deepcopy
from fractions import Fraction
from pathlib import Path

from core.knowledge import Catalog
from core.math import Diagnostic, canonical, fields, identity, load, scalar
from core.synthesis.research import KINDS
from core.synthesis.route_search import methods_for
from library.cover_research import problem, search

CATALOG = Path(__file__).with_name("cover_methods.json")


def double_cover(weights, edges):
    """Exact max flow on two copies of the graph. All outputs remain untrusted."""
    n = len(weights)
    start, end = 2*n, 2*n+1
    residual = [{} for _ in range(2*n+2)]

    def arc(u, v, capacity):
        residual[u][v] = capacity
        residual[v][u] = Fraction(0)

    for i, weight in enumerate(weights):
        arc(start, i, weight)
        arc(n+i, end, weight)
    large = sum(weights, Fraction(1))
    for u, v in edges:
        arc(u, n+v, large)
        arc(v, n+u, large)
    augmentations = 0
    while True:
        parent = {start: None}
        queue = deque([start])
        while queue and end not in parent:
            u = queue.popleft()
            for v, capacity in residual[u].items():
                if capacity > 0 and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if end not in parent:
            break
        path, v = [], end
        while v != start:
            u = parent[v]
            path.append((u, v))
            v = u
        delta = min(residual[u][v] for u, v in path)
        for u, v in path:
            residual[u][v] -= delta
            residual[v][u] += delta
        augmentations += 1
    # Minimum cut selects unreachable left and reachable right copies.
    # Average both orientations for each original primal and edge dual.
    x = [Fraction((i not in parent)+(n+i in parent), 2) for i in range(n)]
    z = [(residual[n+v][u]+residual[n+u][v])/2 for u, v in edges]
    return dict(primal=canonical(x), dual=canonical(z)+[0]*n), augmentations


def _round(weights, edges):
    witness, count = double_cover(weights, edges)
    return (dict(route="round", model="box_lp", threshold="derive", lemma="coordinate_charge",
                 witness=witness), dict(augmentations=count))


def _raise(weights, edges):
    order = sorted(range(len(edges)), key=lambda e: (min(weights[i] for i in edges[e]), e))
    return dict(route="dual", order=order, lemma="tight_endpoints"), dict(edges=len(order))


# Only host implementations may perform edits. A catalog never supplies Python code.
BASE = frozenset(("change_program", "propose_lemma", "provide_proof"))
GENERATORS = {"double_cover": (_round, BASE.union(("change_model", "change_abstraction"))),
              "raise_prices": (_raise, BASE)}


def _scope(data, goal):
    fields(goal, "/goal", ("schema", "scope", "guarantees", "allow"))
    allow = goal["allow"]
    if (type(allow) is not list or any(type(k) is not str or k not in KINDS for k in allow)
            or len(set(allow)) != len(allow)):
        raise Diagnostic("E_AUTHORITY", "/allow", "distinct known edit kinds", allow)
    guarantees = goal["guarantees"]
    if (goal["schema"] != "orproof.cover-goal.v1" or goal["scope"] != "instance"
            or guarantees != [dict(kind="feasible"), dict(kind="ratio", amount=2, reference="optimum")]
            or type(guarantees[1]["amount"]) is not int):
        raise Diagnostic("E_SCOPE", "/goal", "feasibility and instance ratio 2 against optimum", goal)
    instance = problem(data)
    return instance, ["cover_factor", instance.id, guarantees[1]["amount"]]


def discover(data, goal, *, budget=64, withdraw=(), absent=(), catalog=None, meter=None):
    """Charge one attempt per generator, then one per checked proof-graph application."""
    if type(budget) is not int or budget < 0:
        raise Diagnostic("E_BUDGET", "/budget", "nonnegative integer", budget)
    instance, target = _scope(data, goal)
    declarations = load(CATALOG)
    trusted = Catalog(declarations)
    index = Catalog(declarations if catalog is None else catalog, withdrawn=absent)
    facts = [["weighted_edges", instance.id], ["nonnegative_cost", instance.id]]
    facts.extend(["may_edit", instance.id, kind] for kind in sorted(goal["allow"]))
    matches = methods_for(index, facts, target)
    routes, generated, frontier = [], [], []
    for match in matches:
        ref = match["entry"]
        entry = index.entries[ref]
        if match["status"] != "proposal_only":
            match["decision"] = match["status"]
            continue
        if (trusted.entries.get(ref) != entry or entry.generator not in GENERATORS or
                any(trusted.entries.get(dep) != index.entries[dep] for dep in entry.dependencies)):
            match["decision"] = "unregistered_binding"
            continue
        generate, required = GENERATORS[entry.generator]
        match["required_edits"] = sorted(required)
        if not required.issubset(goal["allow"]):
            match["decision"] = "unauthorized"
            continue
        if len(generated) == budget:
            frontier.append(ref)
            match["decision"] = "budget_exhausted"
            continue
        generated.append(ref)
        if meter is not None:
            meter.begin("generator", ref, [match, instance.id])
        route, work = generate(dict(instance.parameters)["w"], data["edges"])
        if meter is not None:
            meter.finish("generated", [route, work])
        name = route["route"]+"."+str(len(routes))
        match.update(decision="generated", candidate=name, work=work,
                     proposal=identity("cover.proposal", route))
        routes.append(route)
    # A segment can stop before the graph contains every requested withdrawal.
    # Defer only names belonging to a specific active, not-yet-generated route.
    deferred = []
    for i, ref in enumerate(frontier, len(routes)):
        rounding = index.entries[ref].generator == "double_cover"
        name = ("round." if rounding else "dual.")+str(i)
        keys = ("", ".run", ".bound", ".lemma", ".recovery")
        if rounding:
            keys += (".model", ".optimal")
        deferred.extend(name+k for k in keys if name+k in withdraw)
    report = search(data, routes, budget=budget-len(generated),
                    withdraw=[ref for ref in withdraw if ref not in deferred], origin="library",
                    meter=meter)
    if (report["task"]["instance"] != instance.id or
            report["task"]["specification"]["guarantees"] != goal["guarantees"]):
        raise Diagnostic("E_BINDING", "/task", "original instance and guarantee", target)
    selected = report["goals"]["original"]["selected"]
    proved = []
    for match in matches:
        if match["decision"] == "generated":
            key = "apply/"+match["candidate"]
            node = report["nodes"][key]
            match.update(result=node["status"], selected=key == selected)
            if node["status"] == "proved":
                cost = node["evidence"]["cost"]
                match["cost"] = cost
                proved.append((scalar("Rat", cost, "/cost"), key))
    # The first proof closes the logical goal. Choosing the cheapest proven
    # output is a separate decision and must not rewrite the proof graph.
    best = min(proved)[1] if proved else None
    report["discovery"] = dict(target=target, facts=facts, matches=matches, generated=generated,
                               absent=sorted(index.withdrawn), goal=deepcopy(goal), frontier=frontier,
                               order="entry_then_substitution", selection="first_proved_by_rule_cost",
                               recommendation=best, criterion="min_proved_cost_then_key",
                               graph_budget=report["budget"], graph_spent=report["spent"],
                               graph_revision=report["revision"])
    report["spent"] += len(generated)
    if deferred:
        report["discovery"]["deferred_withdrawals"] = deferred
    report["budget"] = budget
    if frontier and not selected:
        report["status"] = "unknown"
    report["revision"] = identity("cover.discovery.v1", report["discovery"])
    return report
