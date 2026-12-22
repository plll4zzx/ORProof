"""Shared-capacity integer recourse with exact master cuts and binary region coverage."""
from dataclasses import dataclass
from fractions import Fraction
from itertools import chain
from math import lcm

from core.analysis.scopes import SCHEMA, inspect_scope
from core.math import fields, scalar
from core.revision import require
from core.wire import INTEGER_DIGITS, REPORT
from library import flow


@dataclass(frozen=True)
class Assignment:
    scale: int
    capacity: dict
    fixed: dict
    demand: dict
    costs: dict

    def price(self, plan):
        opened = dict(plan["opened"])
        return (sum(self.fixed[i] for i in opened if opened[i]) +
                sum(self.costs[row["name"]][i]*x for row in plan["parts"] for i, x in row["flow"]))

    def seed(self):
        return dict(demandPrice=[[j, min(self.costs[j].values())] for j in self.demand],
                    capacityPrice=[[i, 0] for i in self.capacity], origin=None)

    def shortage(self, fixed):
        return sum(v for i, v in self.capacity.items() if fixed.get(i, True)) < sum(self.demand.values())

    def dispatch(self, opened):
        """Find a tight supporting cut at this opening. All prices are in scaled units."""
        sites = list(self.capacity)
        clients = list(self.demand)
        seed = dict(self.seed()["demandPrice"])
        arcs = [flow.Arc(0, k, 0, self.capacity[i]*opened[i], 0) for k, i in enumerate(sites, 1)]
        # Restore each client's row minimum after nonnegative-cost transshipment.
        # A strictly slack arc upper bound keeps its forward reduced cost nonnegative.
        arcs.extend(flow.Arc(k, t, 0, self.demand[j]+1, self.costs[j][i]-seed[j])
                    for t, j in enumerate(clients, len(sites)+1) for k, i in enumerate(sites, 1))
        supply = [sum(self.demand.values())] + [0]*len(sites) + [-d for d in self.demand.values()]
        network = flow.Network(tuple(supply), tuple(arcs))
        proof = flow.solve(network)
        require(flow.verify(network, proof)["status"] == "optimal", "E_OPEN", "/recourse",
                "certified complete transportation", "unresolved")
        p = proof["potential"]
        quantities = iter(proof["flow"][len(sites):])
        parts = [dict(name=j, status="feasible", flow=[[i, next(quantities)] for i in sites]) for j in clients]
        plan = dict(opened=[[i, opened[i]] for i in sites], parts=parts)
        u = {j: seed[j]+p[t]-p[0] for t, j in enumerate(clients, len(sites)+1)}
        # For these demand prices, take the smallest feasible nonnegative rent.
        # This strengthens the cut on reopenings while retaining equality here.
        v = {i: max(0, max(u[j]-self.costs[j][i] for j in clients)) for i in sites}
        shift = self.capacity_shift(opened, v)
        return dict(demandPrice=[[j, u[j]+shift] for j in clients],
                    capacityPrice=[[i, v[i]+shift] for i in sites], origin=plan)

    def capacity_shift(self, opened, rents):
        """Price the aggregate capacity constraint when equality holds at the origin."""
        demand = sum(self.demand.values())
        if not demand or demand != sum(self.capacity[i] for i in opened if opened[i]):
            return 0
        # The root bound is concave piecewise linear in the common price.
        # Its slope starts at demand and drops by capacity at each breakpoint.
        breaks = sorted((Fraction(self.fixed[i], cap)-rents[i], cap)
                        for i, cap in self.capacity.items() if cap)
        remaining = demand
        for rate, cap in breaks:
            remaining -= cap
            if remaining <= 0:
                if rate <= 0:
                    return 0
                low = rate.numerator // rate.denominator

                def improvement(q):
                    return demand*q + sum(min(0, (r-q)*k) for r, k in breaks)

                return max((low, low+1), key=improvement)
        raise AssertionError("saturated feasible assignment lacks capacity")


def compile_scope(scope, candidate=None):
    fields(scope, "", ("schema", "model"))
    m = scope["model"]
    require(scope["schema"] == SCHEMA and type(m) is dict and m.get("kind") == "decomposition",
            "E_CAPABILITY", "/model", "shared capacity recourse", "other scope")
    inspect_scope(scope, candidate)
    master, parts = m["master"], m["subproblems"]
    sites, clients = sorted(master), sorted(parts)
    fixed = {i: scalar("Rat", master[i]["fixed"], "/fixed") for i in sites}
    cost = {j: {i: scalar("Rat", parts[j]["cost"][i], "/cost") for i in sites} for j in clients}
    scale = 1
    limit = 10**INTEGER_DIGITS
    for q in chain(fixed.values(), (q for row in cost.values() for q in row.values())):
        scale = lcm(scale, q.denominator)
        require(scale < limit, "E_BUDGET", "/scale", "representable unit", "too large")
    return Assignment(scale, {i: master[i]["capacity"] for i in sites},
                      {i: int(scale*fixed[i]) for i in sites}, {j: parts[j]["demand"] for j in clients},
                      {j: {i: int(scale*cost[j][i]) for i in sites} for j in clients})


@dataclass(frozen=True)
class Inequality:
    constant: int
    coefficients: dict

    def lower(self, fixed):
        return self.constant + sum((a if fixed[i] else 0) if i in fixed else min(0, a)
                                   for i, a in self.coefficients.items())


def inequality(m, cut):
    u, v = dict(cut["demandPrice"]), dict(cut["capacityPrice"])
    return Inequality(sum(m.demand[j]*u[j] for j in m.demand),
                      {i: m.fixed[i]-m.capacity[i]*v[i] for i in m.capacity})


def price_pair(m, plan):
    price = Fraction(m.price(plan), m.scale)
    return [price.numerator, price.denominator]


def solve(scope, candidate=None):
    """Separate at uncovered assignments and close whole regions when a cut suffices."""
    m = compile_scope(scope, candidate)
    cuts = [m.seed()]
    inequalities = [inequality(m, cuts[0])]
    sites = list(m.capacity)
    incumbent = best = None
    visited = 0

    def separate(opened):
        nonlocal incumbent, best
        cut = m.dispatch(opened)
        plan = cut["origin"]
        price = m.price(plan)
        bound = inequality(m, cut)
        require(bound.lower(opened) == price, "E_CUT", "/origin", "tight dual", "gap")
        if best is None or price < best:
            incumbent, best = plan, price
        cuts.append(cut)
        inequalities.append(bound)
        return len(cuts)-1

    def close(prefix):
        if best is not None:
            for k, cut in enumerate(inequalities):
                if cut.lower(prefix) >= best:
                    return k
        return None

    def visit(prefix):
        nonlocal visited
        visited += 1
        require(visited <= REPORT.nodes and len(prefix)+8 < REPORT.depth, "E_BUDGET", "/cover",
                "representable partition tree", "too large")
        if m.shortage(prefix):
            return "capacity"
        k = close(prefix)
        if k is not None:
            return k
        if len(prefix) == len(sites):
            return separate(prefix)
        i = sites[len(prefix)]
        off = visit({**prefix, i: False})
        # A new dual or incumbent may now certify the whole parent.
        k = close(prefix)
        if k is not None:
            return k
        on = visit({**prefix, i: True})
        k = close(prefix)
        return k if k is not None else [off, on]

    if candidate is not None:
        separate({i: bool(candidate["open"][i]) for i in sites})
    cover = visit({})
    return [dict(scale=m.scale, cuts=cuts, cover=cover, plan=incumbent,
                 value=price_pair(m, incumbent) if incumbent is not None else None)]


def vector(v, names, loc, kind=int):
    require(type(v) is list and len(v) == len(names) and
            all(type(row) is list and len(row) == 2 and row[0] == k and type(row[1]) is kind
                for row, k in zip(v, names)), "E_COVERAGE", loc, "complete ordered assignments", "invalid")
    return dict(v)


def check_plan(m, plan):
    fields(plan, "/plan", ("opened", "parts"))
    opened = vector(plan["opened"], m.capacity, "/opened", bool)
    parts = plan["parts"]
    require(type(parts) is list and len(parts) == len(m.demand), "E_COVERAGE", "/parts",
            "all customer rows", "missing or extra")
    used = dict.fromkeys(m.capacity, 0)
    for j, row in zip(m.demand, parts):
        fields(row, "/parts", ("name", "status", "flow"))
        require(row["name"] == j and row["status"] == "feasible", "E_OPEN", "/parts/"+j,
                "completed original demand", "unresolved")
        amounts = vector(row["flow"], m.capacity, "/parts/"+j)
        require(min(amounts.values()) >= 0 and sum(amounts.values()) == m.demand[j],
                "E_RECOVERY", "/parts/"+j, "nonnegative full demand", "mismatch")
        for i, x in amounts.items():
            used[i] += x
    for i in used:
        require(used[i] <= m.capacity[i]*opened[i], "E_COUPLING", "/opened/"+i,
                "shared capacity", used[i])
    return opened


def reconstruct(scope, candidate, answers):
    """Replay every dual, its witness and the exhaustive cover, without solving a network."""
    m = compile_scope(scope, candidate)
    require(type(answers) is list and len(answers) == 1, "E_EVIDENCE", "/answers", "one proof", "invalid")
    a = answers[0]
    fields(a, "/answers/0", ("scale", "cuts", "cover", "plan", "value"))
    require(type(a["scale"]) is int and a["scale"] == m.scale, "E_EVIDENCE", "/scale", m.scale, "mismatch")
    cuts = a["cuts"]
    require(type(cuts) is list and cuts, "E_CUT", "/cuts", "nonempty cuts", "missing")
    bounds = []
    for k, cut in enumerate(cuts):
        fields(cut, "/cuts", ("demandPrice", "capacityPrice", "origin"))
        u = vector(cut["demandPrice"], m.demand, "/demandPrice")
        v = vector(cut["capacityPrice"], m.capacity, "/capacityPrice")
        require(min(v.values()) >= 0 and
                all(u[j]-v[i] <= m.costs[j][i] for j in m.demand for i in m.capacity),
                "E_CUT", f"/cuts/{k}", "dual feasible on every lane", "invalid")
        bound = inequality(m, cut)
        bounds.append(bound)
        if k == 0:
            require(cut == m.seed(), "E_CUT", "/cuts/0", "row minima", "mismatch")
        else:
            p = cut["origin"]
            opened = check_plan(m, p)
            require(bound.lower(opened) == m.price(p), "E_CUT", f"/cuts/{k}", "tight at origin", "gap")
    if a["plan"] is None:
        require(a["value"] is None and a["cover"] == "capacity" and m.shortage({}) and len(cuts) == 1,
                "E_COVERAGE", "/cover", "global capacity shortage", "unproved")
        return m
    check_plan(m, a["plan"])
    price = a["value"]
    require(type(price) is list and all(type(q) is int for q in price) and price == price_pair(m, a["plan"]),
            "E_RECOVERY", "/value", "full cost in original units", "mismatch")
    target = m.price(a["plan"])
    sites = list(m.capacity)

    def check(tree, prefix):
        if tree == "capacity":
            require(m.shortage(prefix), "E_CUT", "/cover", "strict capacity shortage", "invalid")
        elif type(tree) is int:
            require(0 <= tree < len(bounds) and bounds[tree].lower(prefix) >= target,
                    "E_BOUND", "/cover", "valid lower bound over this region", tree)
        else:
            require(type(tree) is list and len(tree) == 2 and len(prefix) < len(sites),
                    "E_COVERAGE", "/cover", "both binary branches", "incomplete")
            i = sites[len(prefix)]
            check(tree[0], {**prefix, i: False})
            check(tree[1], {**prefix, i: True})

    check(a["cover"], {})
    return m
