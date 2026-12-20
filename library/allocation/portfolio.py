"""Shared exact evidence for the complete two-objective allocation problem."""
from math import comb
from pathlib import Path

from core.backends.model import estimate
from core.backends.portfolio import Budget, Checked, Portfolio, quality, replay
from core.knowledge import Catalog
from core.math import Diagnostic, fields, identity, load, scalar
from .data import snapshot
from .model import enumerate_allocations, flow_model, original
from .rewrite import lookup
from .structure import analyze

MODES = {
    "direct": ("greedy", "enumeration"),
    "flow": ("network",),
    "cooperative": ("greedy", "prices", "network"),
    "no_catalog": ("greedy", "prices", "network"),
    "no_rewrite": ("greedy", "prices", "enumeration"),
    "no_reuse": ("greedy", "prices", "network"),
}
CATALOG = Path(__file__).resolve().parents[1] / "catalog.json"


def validate(request):
    keys = ("data", "case", "mode", "quality", "budget", "enumeration_cap")
    if type(request) is dict and "trial_tag" in request:
        keys += ("trial_tag",)
        tag = request["trial_tag"]
        if type(tag) is not str or len(tag) != 64 or any(c not in "0123456789abcdef" for c in tag):
            raise Diagnostic("E_STUDY", "/trial_tag", "scheduled trial identity", tag)
    fields(request, "", keys)
    if type(request["mode"]) is not str or request["mode"] not in MODES:
        raise Diagnostic("E_MODE", "/mode", list(MODES), request["mode"])
    scalar("Nat", request["enumeration_cap"], "/enumeration_cap")
    fields(request["budget"], "/budget", ("wall_ms", "reserve_ms", "memory_bytes"))
    quality(request["quality"], None, None)
    return Budget(**request["budget"])


def greedy(s):
    """Retain locks, then serve early deadlines first at lowest unit price."""
    remaining = list(s.capacity)
    allocation = [list(row) for row in s.locked]
    for row in allocation:
        for j, amount in enumerate(row):
            remaining[j] -= amount
    if min(remaining) < 0:
        raise Diagnostic("E_HEURISTIC", "/capacity", "room for locks", remaining)
    for i in sorted(range(len(s.orders)), key=s.deadlines.__getitem__):
        needed = s.demand[i] - sum(allocation[i])
        for j in sorted(range(len(s.buckets)), key=lambda k: (s.price[k], -s.baseline[i][k], k)):
            if s.allowed(i, j):
                take = min(remaining[j], needed)
                allocation[i][j] += take
                remaining[j] -= take
                needed -= take
            if not needed:
                break
        if needed:
            raise Diagnostic("E_HEURISTIC", "/demand", "constructible plan", s.orders[i])
    return dict(x=[v for row in allocation for v in row])


def price_witness(s):
    """Price the last unit of a capacity-only relaxation."""
    remaining = s.total
    for j in sorted(range(len(s.buckets)), key=s.price.__getitem__):
        remaining -= s.capacity[j]
        if remaining <= 0:
            return dict(price=s.price[j])
    return dict(price=max(s.price))


def encode(s, score):
    return score[0]*(s.total+1) + score[1]


def price_bound(s, payload):
    fields(payload, "/prices", ("price",))
    p = scalar("Nat", payload["price"], "/prices/price")
    # For every usage vector u, sum u = total and u_j <= capacity_j.
    # At most capacity_j units can get the discount max(0, p-price_j).
    cost = s.total*p - sum(c*max(0, p-v) for c, v in zip(s.capacity, s.price))
    # Every displaced baseline unit must be added elsewhere by conservation.
    moved = sum(max(0, sum(col)-cap) for col, cap in zip(zip(*s.baseline), s.capacity))
    return Checked(lower=encode(s, (max(0, cost), moved)))


class Allocation:
    def __init__(self, request, s, root):
        self.request, self.s, self.root = request, s, root
        self.budget = validate(request)
        self.mode = request["mode"]
        self.network = None
        self.obligations = {}
        self.stats = dict(orders=len(s.orders), buckets=len(s.buckets), variables=len(s.orders)*len(s.buckets),
                          eligible=sum(s.allowed(i, j) for i in range(len(s.orders)) for j in range(len(s.buckets))),
                          constraints=len(root.instance.problem.constraints), weight=s.total+1)
        self.checkers = dict(greedy=self.check_point, prices=lambda data: price_bound(s, data),
                             enumeration=self.check_exhaustion, network=self.check_network)
        self.queue = MODES[self.mode]
        self.task = dict(study=identity("allocation.trial.v1", request), root=root.id, snapshot=s.id,
                         objectives=[term.id for term in root.objectives], score="cost*(total+1)+moved")
        self.ledger = self._new_ledger()

    def _new_ledger(self):
        return Portfolio(self.task, self.request["quality"], self.budget,
                         {k: self.checkers[k] for k in self.queue})

    def check_point(self, point):
        result = self.root.evaluate(point)
        if not result["feasible"]:
            raise Diagnostic("E_FEASIBLE", "/point", "all source rules", result["failed_rules"])
        return Checked(upper=encode(self.s, result["score"]), point=point)

    def check_exhaustion(self, payload):
        fields(payload, "/enumeration", ("point",))
        # Never let an untrusted archive trigger an unbounded enumeration in
        # the verifier. Larger searches can still submit a feasible witness.
        direct = enumerate_allocations(self.root, min(10000, self.request["enumeration_cap"]))
        if direct["status"] == "unknown":
            if payload["point"] is not None:
                return self.check_point(payload["point"])
            raise Diagnostic("E_BUDGET", "/enumeration", "enumerable within cap", direct)
        if identity("point", payload["point"]) != identity("point", direct["point"]):
            raise Diagnostic("E_COVERAGE", "/enumeration", "recomputed optimum", payload)
        if direct["status"] == "infeasible":
            return Checked(infeasible=True)
        candidate = self.check_point(direct["point"])
        return Checked(candidate.upper, candidate.upper, candidate.point)

    def prepare(self, source):
        if source == "enumeration":
            count = 1
            n = len(self.s.buckets)
            for demand in self.s.demand:
                count *= comb(demand+n-1, n-1)
                if count > self.request["enumeration_cap"]:
                    raise Diagnostic("E_BUDGET", "/enumeration", self.request["enumeration_cap"], count)
        if source != "network" or self.network is not None:
            return
        size = estimate(self.root.instance)
        self.stats["matrix_estimate"] = size
        if size["estimated_bytes"] > self.budget.memory_bytes:
            raise MemoryError("matrix preflight")
        evidence = analyze(self.s, self.root)
        candidate = flow_model(self.s, self.root)
        self.stats["arcs"] = len(candidate.network.arcs)
        if self.mode != "no_catalog":
            catalog = Catalog(load(CATALOG))
            query = ["reformulate", self.root.id, "minimize", "exact"]
            matches = catalog.search(evidence["facts"], query)
            method = next((r for r in matches if r["entry"] == "unit_flow@1" and r["status"] == "proposal_only"), None)
            if method is None:
                raise Diagnostic("E_METHOD", "/match", "unit flow", matches)
            self.obligations["method"] = method["revision"]
            self.obligations["solver"] = lookup(catalog, candidate.network)["revision"]
        self.network = candidate

    def check_network(self, payload):
        self.prepare("network")
        result = self.network.replay(payload)
        if result["original_status"] == "infeasible":
            return Checked(infeasible=True)
        recovered = self.check_point(result["recovery"]["point"])
        return Checked(encode(self.s, result["lower"]), recovered.upper, recovered.point)

    def produce(self, name):
        if name == "greedy":
            return greedy(self.s)
        if name == "prices":
            return price_witness(self.s)
        if name == "enumeration":
            result = enumerate_allocations(self.root, self.request["enumeration_cap"])
            return dict(point=result["point"])
        if name == "network":
            return self.network.candidate()
        raise Diagnostic("E_SOURCE", "/adapter", "registered adapter", name)

    def refresh(self):
        """Ablation: recheck earlier proofs before each hand-off, without using cached facts."""
        if self.mode == "no_reuse" and self.ledger.events:
            old = self.ledger.report()
            # Keep the checkers bound to the worker that prepares the next
            # model. A second worker here would build the same network again.
            fresh = self._new_ledger()
            replay(fresh, old)
            self.ledger = fresh
            return len(old["events"])
        return 0

    def summarize(self):
        ledger = self.ledger
        score = lambda value: list(divmod(value, self.s.total+1)) if value is not None else None
        return dict(snapshot=self.s.id, root=self.root.id, release="withheld", size=self.stats,
                    revisions=self.obligations, score="cost*(total+1)+moved",
                    lower_pair=score(ledger.lower), upper_pair=score(ledger.upper),
                    pending=[k for k in self.queue if not any(e.get("source") == k and
                             e.get("status") == "verified" for e in ledger.events)],
                    ledger=ledger.report())


def restore(request, saved):
    """Rebuild task and mathematical facts. Timing observations confer no proof authority."""
    validate(request)
    s = snapshot(request["data"], request["case"])
    session = Allocation(request, s, original(s))
    if type(saved) is not dict or type(saved.get("ledger")) is not dict:
        raise Diagnostic("E_REPLAY", "/allocation", "archived ledger", "missing")
    replay(session.ledger, saved["ledger"])
    # An interrupted build may have measured size without submitting a solution.
    actual = session.summarize()
    for field in ("snapshot", "root", "release", "score", "lower_pair", "upper_pair", "pending", "revisions"):
        if field == "revisions" and not any(e.get("source") == "network" and e.get("status") == "verified"
                                            for e in session.ledger.events):
            continue
        if identity("summary", saved.get(field)) != identity("summary", actual[field]):
            raise Diagnostic("E_REPLAY", "/"+field, "host reconstruction", "mismatch")
    return actual
