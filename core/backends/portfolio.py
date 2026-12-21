"""Evidence exchange for checked objectives, independent of any solver protocol."""
from copy import deepcopy
from dataclasses import dataclass
from fractions import Fraction
from math import lcm

from core.math import Diagnostic, canonical, fields, identity, scalar


@dataclass(frozen=True)
class Window:
    wall_ms: int
    reserve_ms: int

    def __post_init__(self):
        if (type(self.wall_ms) is not int or type(self.reserve_ms) is not int or
                not 0 <= self.reserve_ms <= self.wall_ms):
            raise Diagnostic("E_BUDGET", "/window", "integer 0 <= reserve <= wall", vars(self))

    @property
    def end(self):
        return self.wall_ms * 1000000

    @property
    def submit(self):
        return self.end - self.reserve_ms * 1000000


@dataclass(frozen=True)
class Budget(Window):
    memory_bytes: int

    def __post_init__(self):
        if (any(type(x) is not int or x < 0 for x in (self.wall_ms, self.reserve_ms, self.memory_bytes))
                or self.reserve_ms > self.wall_ms or self.memory_bytes > 2**63-1):
            raise Diagnostic("E_BUDGET", "/resources", "nonnegative limits and reserve within time", vars(self))


def quality(spec, lower, upper):
    """Report the integer comparison. Never round a displayed percentage for a decision."""
    fields(spec, "/quality", ("reference", "tolerance"))
    ref = spec["reference"]
    eps = scalar("Rat", spec["tolerance"], "/quality/tolerance")
    if ref not in ("absolute", "incumbent", "optimum") or eps < 0:
        raise Diagnostic("E_QUALITY", "/quality", "known reference and nonnegative tolerance", spec)
    result = dict(reference=ref, tolerance=canonical(eps), reached=False)
    if lower is None or upper is None:
        return dict(result, reason="missing_bound")
    if type(lower) is not int or type(upper) is not int or lower > upper:
        raise Diagnostic("E_CONFLICT", "/bounds", "ordered exact integers", [lower, upper])
    base = {"absolute": 1, "incumbent": upper, "optimum": lower}[ref]
    left, right = (upper-lower)*eps.denominator, base*eps.numerator
    return dict(result, gap=upper-lower, base=base, left=left, right=right,
                reached=left <= right, reason="cross_product")


def exact_quality(spec, lower, upper, direction):
    """Use original objective units. Scale only the comparison, never a bound."""
    if direction not in ("minimize", "maximize"):
        raise Diagnostic("E_DIRECTION", "/direction", "minimize or maximize", direction)
    result = quality(spec, None, None)
    if lower is None or upper is None:
        return result
    lo = scalar("Rat", lower, "/lower")
    hi = scalar("Rat", upper, "/upper")
    if lo > hi:
        raise Diagnostic("E_CONFLICT", "/bounds", "ordered bounds", canonical([lo, hi]))
    ref = spec["reference"]
    if ref != "absolute" and lo < 0:
        return dict(result, reason="negative_lower")
    incumbent, dual = (hi, lo) if direction == "minimize" else (lo, hi)
    base = {"absolute": 1, "incumbent": incumbent, "optimum": dual}[ref]
    eps = scalar("Rat", spec["tolerance"], "/quality/tolerance")
    scale = lcm(lo.denominator, hi.denominator)
    left = int((hi - lo) * scale) * eps.denominator
    right = int(base * scale) * eps.numerator
    return dict(result, gap=canonical(hi - lo), base=canonical(base), scale=scale,
                left=left, right=right, reached=left <= right, reason="cross_product")


@dataclass(frozen=True)
class Checked:
    """Only host callbacks construct these facts after checking the original problem."""
    lower: object = None
    upper: object = None
    point: object = None
    infeasible: bool = False
    direction: object = None  # None preserves the integer minimization protocol.

    def __post_init__(self):
        kinds = (int,) if self.direction is None else (int, Fraction)
        primal = self.lower if self.direction == "maximize" else self.upper
        if (self.direction not in (None, "maximize", "minimize") or
                type(self.infeasible) is not bool or
                any(x is not None and type(x) not in kinds for x in (self.lower, self.upper)) or
                (primal is None) != (self.point is None) or
                self.infeasible != (self.lower is None and self.upper is None)):
            raise Diagnostic("E_EVIDENCE", "/checked", "bound, feasible witness, or infeasibility", vars(self))


class Portfolio:
    """Received payloads are inert. Recheck before merging and again on archive replay."""
    def __init__(self, task, spec, budget, checkers, *, direction=None):
        self.spec = deepcopy(spec)
        self.budget = budget
        self.checkers = dict(checkers)
        self.direction = direction
        subject = [task, spec, vars(budget), list(self.checkers)]
        self.scope = (identity("portfolio.min.v1", subject) if direction is None else
                      identity("portfolio.exact.v2", [direction, subject]))
        self.lower = self.upper = self.point = None
        self.providers = dict(lower=None, upper=None)
        self.quality = self._quality(None, None)
        self.events, self.curve = [], []
        self.stop = None
        self.elapsed = 0

    def _quality(self, lo, hi):
        if self.direction is None:
            return quality(self.spec, lo, hi)
        return exact_quality(self.spec, lo, hi, self.direction)

    def _time(self, when):
        if type(when) is not int or when < self.elapsed:
            raise Diagnostic("E_TIME", "/event", f"integer ns >= {self.elapsed}", when)
        self.elapsed = when

    def _merge(self, source, fact):
        if fact.infeasible:
            if self.point is not None:
                raise Diagnostic("E_CONFLICT", "/proof", "consistent with feasible witness", "infeasible")
            self.stop = "infeasible"
            return
        lo, hi = self.lower, self.upper
        take_lo = fact.lower is not None and (lo is None or fact.lower > lo)
        take_hi = fact.upper is not None and (hi is None or fact.upper < hi)
        lo = fact.lower if take_lo else lo
        hi = fact.upper if take_hi else hi
        self.quality = self._quality(lo, hi)
        if take_lo:
            self.providers["lower"] = source
        if take_hi:
            self.providers["upper"] = source
        take_point = take_lo if self.direction == "maximize" else take_hi
        if take_point:
            self.point = deepcopy(fact.point)
        self.lower, self.upper = lo, hi
        if lo is not None and lo == hi:
            self.stop = "optimal"
        elif self.quality["reached"]:
            self.stop = "quality"

    def receive(self, source, scope, payload, arrived, clock):
        self._time(arrived)
        event = dict(source=source, scope=scope, payload=deepcopy(payload), arrived_ns=arrived)
        fact = None
        if self.stop:
            status = "historical"
        elif scope != self.scope or type(source) is not str or source not in self.checkers:
            status = "foreign"
        elif arrived >= self.budget.submit:
            status = "late"
            self.stop = "timeout"
        else:
            try:
                fact = self.checkers[source](deepcopy(payload))
                if not isinstance(fact, Checked):
                    raise TypeError("host checker must return Checked")
                if fact.direction != self.direction:
                    raise Diagnostic("E_DIRECTION", "/checked", self.direction, fact.direction)
                status = "verified"
            except Diagnostic as exc:
                status = "rejected"
                event["diagnostic"] = exc.record()
        self._time(clock())
        if not self.stop and self.elapsed >= self.budget.end:
            self.stop, status = "timeout", "late"
        if status == "verified":
            self._merge(source, fact)
            self.curve.append(dict(at_ns=self.elapsed, source=source,
                                   lower=canonical(self.lower), upper=canonical(self.upper),
                                   quality=self.quality, providers=dict(self.providers)))
        self.events.append(dict(event, finished_ns=self.elapsed, status=status))

    def interrupt(self, reason, when):
        if reason not in ("timeout", "cancelled", "memory_limit", "exhausted", "worker_error"):
            raise Diagnostic("E_STOP", "/reason", "resource or search termination", reason)
        if not self.stop:
            self._time(when)
            self.stop = reason
            self.events.append(dict(interrupt=reason, at_ns=when))

    def report(self):
        return deepcopy(dict(scope=self.scope, lower=canonical(self.lower), upper=canonical(self.upper),
                             point=self.point,
                             providers=self.providers, stop=self.stop, quality=self.quality,
                             curve=self.curve, events=self.events, elapsed_ns=self.elapsed,
                             trust="host_exact", family="open"))


def replay(ledger, report):
    """Use a fresh host ledger. No saved verdict, witness value or curve is imported."""
    if type(report) is not dict or report.get("scope") != ledger.scope:
        raise Diagnostic("E_SCOPE", "/portfolio", ledger.scope, "foreign archive")
    rows = report.get("events")
    if type(rows) is not list:
        raise Diagnostic("E_REPLAY", "/events", "list", type(rows).__name__)
    for row in rows:
        if type(row) is dict and "interrupt" in row:
            ledger.interrupt(row["interrupt"], row.get("at_ns"))
            continue
        if type(row) is not dict or any(k not in row for k in ("arrived_ns", "finished_ns", "source", "scope", "payload")):
            raise Diagnostic("E_REPLAY", "/events", "complete event", row)
        ledger.receive(row["source"], row["scope"], row["payload"], row["arrived_ns"], lambda: row["finished_ns"])
    actual = ledger.report()
    if identity("portfolio.report", actual) != identity("portfolio.report", report):
        raise Diagnostic("E_REPLAY", "/portfolio", "recomputed evidence and timeline", "mismatch")
    return actual
