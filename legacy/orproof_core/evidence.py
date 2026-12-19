"""Replay legacy trees and compose independently checked facts."""
from dataclasses import asdict

from .contracts import fields
from .model import need
from .scheduling import jobs_of, lower_bound


def verify(m, c):
    need(type(c) is dict and set(c) == {"point", "tree"}, "bad certificate")
    u = m.value(c["point"]) if c["point"] is not None else None

    def walk(box, t):
        if type(t) is list:
            need(len(t) == 2 and type(t[0]) is str and t[0] in box, "bad split")
            k, ch = t
            a, b = box[k]
            need(
                a < b and type(ch) is list and len(ch) == b - a + 1, "missing branch or no progress"
            )
            bounds = [walk({**box, k: (i, i)}, v) for i, v in enumerate(ch, a)]
            return min((v for v in bounds if v is not None), default=None)
        need(t in ("empty", "cut", "point", "open"), "bad node")
        z = m.lower(box)
        if t == "empty":
            need(z is None, "unproved infeasibility")
        if t in ("point", "cut"):
            need(z is not None and u is not None and z >= u, "unproved cutoff")
        if t == "point":
            need(all(a == b for a, b in box.values()), "not a point")
        return z

    l = walk(m.box, c["tree"])
    if l is None:
        need(u is None, "inconsistent witness")
        return {"status": "infeasible"}
    need(u is None or l <= u, "invalid interval")
    lo, hi = (l, u) if m.sign == 1 else (None if u is None else -u, -l)
    return {
        "status": "optimal" if l == u else "feasible" if u is not None else "unknown",
        "lower": lo,
        "upper": hi,
        "point": c["point"],
    }


BUNDLE = "orproof.evidence.v1"


class Ledger:
    """Monotone root facts, maintained in the original objective direction."""

    def __init__(self, model):
        self.model = model
        self.scope = asdict(model.scope)
        self.lower = self.upper = self.point = None
        self.empty = False
        self.trace = []

    def _merge(self, lower, upper, point):
        if self.empty:
            need(point is None, "E_CONFLICT: point in empty model")
            return
        lo = max((v for v in (self.lower, lower) if v is not None), default=None)
        hi = min((v for v in (self.upper, upper) if v is not None), default=None)
        need(lo is None or hi is None or lo <= hi, "E_CONFLICT: incompatible facts")
        if point is not None and (
            self.point is None
            or (self.model.sign == 1 and hi != self.upper)
            or (self.model.sign == -1 and lo != self.lower)
        ):
            self.point = dict(point)
        self.lower, self.upper = lo, hi

    def _interval(self, ranges):
        box = self.model.box.copy()
        need(type(ranges) is dict and ranges.keys() <= box.keys(), "E_REGION: invalid keys")
        for key, bounds in ranges.items():
            lo, hi = box[key]
            need(
                type(bounds) is list
                and len(bounds) == 2
                and all(type(x) is int for x in bounds)
                and lo <= bounds[0] <= bounds[1] <= hi,
                "E_REGION: outside root",
            )
            box[key] = tuple(bounds)
        value = self.model.lower(box)
        if box == self.model.box:
            if value is None:
                need(self.point is None, "E_CONFLICT: point in empty model")
                self.empty = True
            elif self.model.sign == 1:
                self._merge(value, None, None)
            else:
                self._merge(None, -value, None)
        fact = {"region": ranges, "root": box == self.model.box}
        if value is None:
            fact["empty"] = True
        elif self.model.sign == 1:
            fact["lower"] = value
        else:
            fact["upper"] = -value
        return fact

    def add(self, step):
        need(type(step) is dict, "E_EVIDENCE: expected step")
        kind = step.get("kind")
        detail = {}
        if kind == "point":
            fields(step, "kind point", kind)
            point = step["point"]
            value = self.model.value(point)
            if self.model.sign == 1:
                self._merge(None, value, point)
            else:
                self._merge(-value, None, point)
            detail["cost"] = self.model.sign * value
        elif kind == "workload":
            fields(step, "kind", kind)
            bound = lower_bound(jobs_of(self.model))
            self._merge(bound, None, None)
            detail["lower"] = bound
        elif kind == "interval":
            fields(step, "kind region", kind)
            detail = self._interval(step["region"])
        elif kind == "tree":
            fields(step, "kind certificate", kind)
            result = verify(self.model, step["certificate"])
            detail = {key: val for key, val in result.items() if key != "point"}
            if result["status"] == "infeasible":
                need(self.point is None, "E_CONFLICT: point in empty model")
                self.empty = True
            else:
                self._merge(result["lower"], result["upper"], result["point"])
        else:
            raise ValueError("E_EVIDENCE: unknown evidence kind")
        self.trace.append({"kind": kind, "fact": detail, "root": self.result()})

    def result(self):
        if self.empty:
            return {"status": "infeasible"}
        status = "unknown"
        if self.point is not None:
            status = "optimal" if self.lower == self.upper else "feasible"
        return {
            "status": status,
            "lower": self.lower,
            "upper": self.upper,
            "point": None if self.point is None else self.point.copy(),
        }


def bundle(model, steps):
    return {"schema": BUNDLE, "scope": asdict(model.scope), "steps": steps}


def replay(model, obj):
    fields(obj, "schema scope steps", "evidence")
    need(obj["schema"] == BUNDLE, "E_SCHEMA: unknown evidence version")
    ledger = Ledger(model)
    need(obj["scope"] == ledger.scope, "E_SCOPE: evidence belongs to a different model or instance")
    need(type(obj["steps"]) is list and obj["steps"], "E_EVIDENCE: expected nonempty steps")
    for index, step in enumerate(obj["steps"]):
        try:
            ledger.add(step)
        except ValueError as error:
            raise ValueError(f"step {index}: {error}") from error
    return {**ledger.result(), "scope": ledger.scope, "trace": ledger.trace}
