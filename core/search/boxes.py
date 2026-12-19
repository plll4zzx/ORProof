"""Local finite-box proof rules and ordered frontier. No selector or solver dependency."""
from dataclasses import dataclass
from math import prod

from core.math import Diagnostic, canonical, fields, identity

from .intervals import Layout

SCHEMA = "orproof.box-cover.v1"
MAX_NODES = 100000
MAX_WORK = 3000000


@dataclass(frozen=True)
class Region:
    id: str
    box: tuple
    dual: object
    excluded: tuple
    rank: int

    def record(self):
        return dict(id=self.id, box=canonical(self.box), dual=canonical(self.dual),
                    excluded=list(self.excluded), rank=self.rank)


class Ledger:
    """An operation replaces one live region only after every premise has been checked."""
    def __init__(self, instance, spend=None):
        self.budget = MAX_WORK
        self.meter = spend
        self.instance, self.instance_id = instance, instance.id
        self.layout = Layout(instance, self.spend)
        self.minimize = instance.problem.direction == "minimize"
        self.nodes = 1
        self.root = self.region(self.layout.root)
        self.pending = {self.root.id: self.root}
        self.rank = self.root.rank
        self.best, self.point = None, None
        self.events = []

    def spend(self, n):
        self.budget -= n
        if self.budget < 0:
            raise Diagnostic("E_BUDGET", "/search", "interval work within limit", MAX_WORK)
        if self.meter is not None:
            self.meter(n)

    def region(self, box):
        dual, excluded = self.layout.bounds(box)
        # A width-w split replaces a factor w+1 by w copies of 1. A leaf weighs 1.
        if sum((hi - lo + 1).bit_length() for lo, hi in box if lo != hi) > 8192:
            raise Diagnostic("E_BUDGET", "/search/rank", "rank encoding up to 8192 bits", "too wide")
        rank = prod(hi - lo + 2 for lo, hi in box if lo != hi)
        return Region(identity("box.v1", [self.instance_id, box]), box, dual, excluded, rank)

    def at(self, index):
        if type(index) is not int or not 0 <= index < len(self.pending):
            raise Diagnostic("E_INDEX", "/search/focus", len(self.pending), index)
        self.spend(len(self.pending))
        return list(self.pending.values())[index]

    def improves(self, value):
        return self.best is None or (value < self.best if self.minimize else value > self.best)

    def bounds(self):
        # Closed nonempty regions are accounted for by the incumbent. Empty regions
        # may safely contribute a weak bound until explicitly discharged.
        values = [r.dual for r in self.pending.values()]
        if self.best is not None:
            values.append(self.best)
        dual = (min if self.minimize else max)(values) if values else None
        lower, upper = (dual, self.best) if self.minimize else (self.best, dual)
        return dict(lower=canonical(lower), upper=canonical(upper))

    def closed(self):
        return not self.pending or (self.best is not None and
                                    all(not self.improves(r.dual) for r in self.pending.values()))

    def transition(self, key, op, *, axis=None, values=None):
        if type(key) is not str or key not in self.pending:
            raise Diagnostic("E_REGION", "/search/region", "live region in this instance", key)
        parent = self.pending[key]
        row = dict(region=key, op=op)
        children = []
        best, point = self.best, self.point
        if op == "split":
            if type(axis) is not int or not 0 <= axis < len(parent.box):
                raise Diagnostic("E_INDEX", "/search/axis", len(parent.box), axis)
            lo, hi = parent.box[axis]
            if lo == hi:
                raise Diagnostic("E_RANK", "/search/axis", "unfixed variable", axis)
            width = hi - lo + 1
            if self.nodes + width > MAX_NODES:
                raise Diagnostic("E_BUDGET", "/search/children", MAX_NODES, self.nodes + width)
            self.spend(width)
            if values is None:
                values = list(range(lo, hi + 1))
            if (type(values) is not list or len(values) != width or
                    any(type(v) is not int or not lo <= v <= hi for v in values) or len(set(values)) != width):
                raise Diagnostic("E_COVERAGE", "/search/values", dict(low=lo, high=hi, exactly_once=True), values)
            for value in values:
                child = parent.box[:axis] + ((value, value),) + parent.box[axis+1:]
                children.append(self.region(child))
            row.update(axis=axis, values=list(values), children=[c.id for c in children])
        elif op == "visit":
            if any(lo != hi for lo, hi in parent.box):
                raise Diagnostic("E_LEAF", "/search/region", "singleton", key)
            decision = self.layout.unpack(tuple(lo for lo, _ in parent.box))
            evaluation = self.instance.evaluate(decision)
            if evaluation.objective != parent.dual or evaluation.feasible != (not parent.excluded):
                raise Diagnostic("E_CONFLICT", "/search/point", "interval and original evaluation agree", key)
            candidate = {k: canonical(v) for k, v in decision.items()}
            if evaluation.feasible and self.improves(evaluation.objective):
                best, point = evaluation.objective, candidate
            row.update(point=candidate, feasible=evaluation.feasible, objective=canonical(evaluation.objective))
        elif op == "exclude":
            if not parent.excluded:
                raise Diagnostic("E_EMPTY", "/search/region", "constraint excludes entire region", key)
            row.update(constraints=list(parent.excluded))
        elif op == "prune":
            if self.improves(parent.dual):
                raise Diagnostic("E_PRUNE", "/search/region", "bound meets checked incumbent",
                                 [canonical(parent.dual), canonical(self.best)])
            row.update(dual=canonical(parent.dual), incumbent=canonical(self.best))
        else:
            raise Diagnostic("E_RULE", "/search/op", ["split", "visit", "exclude", "prune"], op)
        lost = parent.rank - sum(c.rank for c in children)
        if lost <= 0:
            raise Diagnostic("E_RANK", "/search/transition", "positive decrease", lost)
        del self.pending[key]
        self.pending.update((c.id, c) for c in children)
        self.nodes += len(children)
        self.rank -= lost
        self.best, self.point = best, point
        self.events.append(row)
        return row

    def snapshot(self):
        return dict(schema=SCHEMA, instance=self.instance_id, direction=self.instance.problem.direction,
                    root=self.root.id, events=list(self.events), frontier=[r.record() for r in self.pending.values()],
                    incumbent=self.point, bounds=self.bounds(), remaining_rank=self.rank)

    def output(self, op):
        if op == "suspend":
            if not self.pending:
                raise Diagnostic("E_FRONTIER", "/search/exit", "pending work", 0)
            return dict(kind="partial", certificate=self.snapshot())
        if op != "finish" or not self.closed():
            raise Diagnostic("E_COVERAGE", "/search/exit", "empty frontier or matching bounds",
                             dict(remaining=len(self.pending), bounds=self.bounds()))
        if self.point is None:
            return dict(kind="infeasible", certificate=self.snapshot())
        return dict(kind="solution", point=self.point, certificate=self.snapshot())


def verify_cover(instance, output):
    """Reconstruct from the host box and local claims alone. Never run a candidate."""
    cert = output["certificate"]
    fields(cert, "/certificate", ("schema", "instance", "direction", "root", "events", "frontier",
                                  "incumbent", "bounds", "remaining_rank"))
    if cert["schema"] != SCHEMA or cert["instance"] != instance.id:
        raise Diagnostic("E_SCOPE", "/certificate", [SCHEMA, instance.id], [cert["schema"], cert["instance"]])
    events = cert["events"]
    if type(events) is not list or len(events) > MAX_NODES:
        raise Diagnostic("E_EVIDENCE", "/certificate/events", "bounded event list", type(events).__name__)
    ledger = Ledger(instance)
    for index, item in enumerate(events):
        path = f"/certificate/events/{index}"
        if type(item) is not dict:
            raise Diagnostic("E_EVIDENCE", path, "rule application", type(item).__name__)
        try:
            actual = ledger.transition(item.get("region"), item.get("op"), axis=item.get("axis"),
                                       values=item.get("values"))
        except Diagnostic as exc:
            raise Diagnostic(exc.code, path + exc.path, exc.expected, exc.actual) from exc
        if identity("box-event", item) != identity("box-event", actual):
            raise Diagnostic("E_EVIDENCE", path, "recomputed rule premises and conclusion", "mismatch")
    expected = ledger.output("suspend" if output["kind"] == "partial" else "finish")
    for key, value in expected["certificate"].items():
        if key != "events" and identity("cover-field", value) != identity("cover-field", cert[key]):
            raise Diagnostic("E_EVIDENCE", "/certificate/" + key, "rebuilt cover", "mismatch")
    if identity("box-exit", output) != identity("box-exit", expected):
        raise Diagnostic("E_EXIT", "/exit", "reconstructed search result", output["kind"])
    return ledger
