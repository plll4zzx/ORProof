"""Compile a general allocation snapshot to typed terms and two integral flow networks."""
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb

from core.formulations import Clause, Formulation, Link, Root, register
from core.math import Diagnostic, elaborate, fields, identity
from core.problem import declare
from library.flow import Arc, Network, solve, verify
from .data import Snapshot


def _flat(matrix):
    return tuple(x for row in matrix for x in row)


@lru_cache(maxsize=32)
def _template(m, n, maximum):
    size = m * n
    params = {k: ["Vec", length, "Nat"] for k, length in
              (("demand", m), ("capacity", n), ("eligible", size), ("locked", size),
               ("purchase", n), ("price", n), ("baseline", size))}

    def at(name, index):
        return ["at", name, index]

    def column(j):
        return ["sum", "i", m, at("x", ["+", ["*", "i", n], j])]

    groups = [
        [["==", ["sum", "j", n, at("x", ["+", i * n, "j"])], at("demand", i)] for i in range(m)],
        [["<=", column(j), at("capacity", j)] for j in range(n)],
        [["<=", at("x", k), at("eligible", k)] for k in range(size)],
        [["<=", at("locked", k), at("x", k)] for k in range(size)],
        [["<=", column(j), at("purchase", j)] for j in range(n)],
    ]
    problem = declare(dict(schema="orproof.problem.v1", params=params,
                           decisions={"x": {"type": ["Vec", size, "Nat"], "domain": [0, maximum]}},
                           assumptions=[], constraints=list(_flat(groups)), direction="minimize",
                           objective=["sum", "j", n, ["*", column("j"), at("price", "j")]]))
    secondary = elaborate(["sum", "k", size, ["max", 0, ["-", at("x", "k"), at("baseline", "k")]]],
                          {d.name: d.kind for d in problem.params + problem.decisions}, "/secondary/0")
    rows = iter(t.path for t in problem.constraints)
    terms = [tuple(next(rows) for _ in group) for group in groups]
    return problem, secondary, (*terms, (problem.objective.path, secondary.path))


def original(s):
    m, n = len(s.orders), len(s.buckets)
    p, secondary, terms = _template(m, n, max(s.demand))
    instance = p.bind(dict(demand=s.demand, capacity=s.capacity, price=s.price,
                           baseline=_flat(s.baseline), locked=_flat(s.locked),
                           eligible=[s.demand[i] if s.allowed(i, j) else 0
                                     for i in range(m) for j in range(n)],
                           purchase=[limit or s.total for limit in s.purchase_limits]))
    sources = (("demand",), ("capacity",), ("shifts", "deadlines"), ("locked",),
               ("purchase_limits", "authorization"), ("price", "baseline"))
    clauses = tuple(Clause(rule, paths, fields_) for rule, paths, fields_ in zip(s.rules, terms, sources))
    return Root(instance, s.id, (secondary,), clauses)


def _axes(s):
    return (("orders", s.orders), ("buckets", s.buckets))


def direct(root, s):
    links = tuple(Link(c.rule.key, c.original_terms) for c in root.clauses)
    return Formulation(root, "allocation", identity("allocation.v1", [root.instance.id, root.secondary[0].id]),
                       "exact", "identity", "identity", ("cost", "changed"), links, _axes(s))


def enumerate_allocations(root, limit=100000):
    """Generate all row compositions, recheck typed terms and keep both objectives."""
    data = dict(root.instance.parameters)
    width = len(data["capacity"])
    count = 1
    for demand in data["demand"]:
        count *= comb(demand + width - 1, width - 1)
        if count > limit:
            return dict(status="unknown", reason="enumeration_limit", limit=limit)

    def options(amount):
        for cuts in combinations_with_replacement(range(amount + 1), width - 1):
            yield tuple(b - a for a, b in zip((0, *cuts), (*cuts, amount)))

    best, witness, feasible = None, None, 0
    for rows in product(*(options(amount) for amount in data["demand"])):
        point = {"x": _flat(rows)}
        result = root.evaluate(point)
        if result["feasible"]:
            feasible += 1
            if best is None or result["score"] < best:
                best, witness = result["score"], point
    return dict(status="optimal" if feasible else "infeasible", candidates=count,
                feasible_count=feasible, score=best, point=witness)


@dataclass(frozen=True)
class FlowModel:
    snapshot: Snapshot
    form: Formulation
    network: Network
    cells: tuple  # (order, bucket, first arc). The second parallel arc stores added units.

    @property
    def weight(self):
        return self.snapshot.total + 1

    def encode(self, point):
        original_result = self.form.root.evaluate(point)
        if not original_result["feasible"]:
            raise Diagnostic("E_FEASIBLE", "/point", "feasible source", original_result["failed_rules"])
        s = self.snapshot
        n = len(s.buckets)
        flow = [0] * len(self.network.arcs)
        for i, j, k in self.cells:
            amount = point["x"][i * n + j]
            flow[k] = min(amount, s.baseline[i][j])
            flow[k + 1] = amount - flow[k]
            flow[j] += amount
        value = self.network.value(flow)
        cost, changes = original_result["score"]
        if value != self.weight * cost + changes:
            raise Diagnostic("E_OBJECTIVE_MAP", "/flow", [cost, changes], value)
        return tuple(flow)

    def decode(self, flow):
        """Decode even noncanonical parallel-arc splits, then check every original rule."""
        value = self.network.value(flow)
        n = len(self.snapshot.buckets)
        x = [0] * (len(self.snapshot.orders) * n)
        for i, j, k in self.cells:
            a, b = self.network.arcs[k:k+2]
            if (a.tail, a.head, b.tail, b.head) != (i, len(self.snapshot.orders) + j) * 2:
                raise Diagnostic("E_PARAMETER_MAP", f"/arcs/{k}", [i, j], "unexpected endpoints")
            x[i * n + j] = flow[k] + flow[k + 1]
        point = {"x": x}
        original_result = self.form.root.evaluate(point)
        cost, changes = original_result["score"]
        encoded = divmod(value, self.weight)
        if cost != encoded[0] or changes > encoded[1]:
            raise Diagnostic("E_OBJECTIVE_MAP", "/flow", "nonincreasing recovery", encoded)
        if self.form.relation == "exact" and not original_result["feasible"]:
            raise Diagnostic("E_RECOVERY", "/flow", "feasible", original_result["failed_rules"])
        return dict(point=point, encoded_score=encoded,
                    normalization="retain_first" if changes < encoded[1] else "canonical",
                    **original_result)

    def candidate(self):
        return dict(formulation=self.form.id, parameters={k: list(v) for k, v in self.form.parameter_map},
                    evidence=solve(self.network))

    def replay(self, candidate):
        fields(candidate, "/candidate", ("formulation", "parameters", "evidence"))
        fields(candidate["parameters"], "/candidate/parameters", ("orders", "buckets"))
        for axis, labels in _axes(self.snapshot):
            actual = candidate["parameters"][axis]
            if actual != list(labels):
                raise Diagnostic("E_PARAMETER_MAP", "/candidate/parameters/" + axis, labels, actual)
        if candidate["formulation"] != self.form.id:
            raise Diagnostic("E_SCOPE", "/candidate/formulation", self.form.id, candidate["formulation"])
        proof = candidate["evidence"]
        result = verify(self.network, proof)
        if result["status"] == "infeasible":
            self.form.require_transfer("infeasible")
            return dict(encoded=result, original_status="infeasible")
        decoded = self.decode(proof["flow"])
        if decoded["score"] != decoded["encoded_score"]:
            raise Diagnostic("E_OBJECTIVE_MAP", "/candidate", decoded["encoded_score"], decoded["score"])
        if decoded["feasible"]:
            # A feasible recovery attaining even a relaxed lower bound closes this instance.
            self.encode(decoded["point"])
        return dict(encoded=result, lower=decoded["encoded_score"], recovery=decoded,
                    original_status="optimal" if decoded["feasible"] else "unknown")


def flow_model(s, root, *, relax_deadlines=False):
    if root.snapshot != s.id or root.id != original(s).id:
        raise Diagnostic("E_SCOPE", "/root", "unmodified allocation root for this snapshot", root.id)
    m, n = len(s.orders), len(s.buckets)
    sink = m + n
    arcs = [Arc(m + j, sink, 0, cap, 0) for j, cap in enumerate(s.capacity)]
    cells = []
    for i in range(m):
        for j in range(n):
            if not relax_deadlines and not s.allowed(i, j):
                continue
            cost = (s.total + 1) * s.price[j]
            cells.append((i, j, len(arcs)))
            # Late execution feedback can exceed the reference quantity. Lock
            # the excess on the surcharge arc without moving the reference.
            locked, reference = s.locked[i][j], s.baseline[i][j]
            arcs.extend([Arc(i, m + j, min(locked, reference), reference, cost),
                         Arc(i, m + j, max(0, locked-reference), s.demand[i], cost + 1)])
    network = Network((*s.demand, *((0,) * n), -s.total), tuple(arcs))
    deadline_rows = tuple(f"forbid/{i}/{j}" for i in range(m) for j in range(n) if not s.allowed(i, j))
    rows = [tuple(f"supply/{i}" for i in range(m)), tuple(f"arc/{j}/upper" for j in range(n)),
            deadline_rows or ("all_routes_eligible",),
            tuple(f"arc/{k}/lower" for _, _, k in cells) or ("no_locked_routes",),
            tuple(f"arc/{j}/upper" for j in range(n)), ("arc_costs", "parallel_arc_surcharge")]
    links = tuple(Link(rule.key, (), "relaxed") if relax_deadlines and index == 2
                  else Link(rule.key, rows[index]) for index, rule in enumerate(s.rules))
    form = Formulation(root, "no_deadline" if relax_deadlines else "flow", network.id,
                       "relaxation" if relax_deadlines else "exact", "retain_first.v1", "sum_parallel.v1",
                       (f"div {s.total + 1}", f"mod {s.total + 1} after normalization"), links, _axes(s))
    return FlowModel(s, form, network, tuple(cells))


def formulate(s):
    root = original(s)
    exact = flow_model(s, root)
    relaxed = flow_model(s, root, relax_deadlines=True)
    forms = register(root, (direct(root, s), exact.form, relaxed.form))
    return forms, exact, relaxed
