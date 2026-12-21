"""Trusted event adapter for rehearsing changes to a fixed-decision task."""
from hashlib import sha256
import json

from core.decision import require
from core.math import fields, identity
from core.semantics import read
from core.wire import Bounds

# Keep all 33 receipts plus the input prefix within the outer report budget.
RECEIPT = Bounds(400000, 64, 24000)
SCHEMA = "orproof.fixed-events.v1"
LOCKS = "__fixed_commitments"
ROLES = {"rhs": "rules", "price": "pricing", "freeze": "operations"}


def next_snapshot(event):
    # Parent is included in data, so a return to the same numerical task
    # cannot revive an earlier snapshot. Retry arrival times are not revisions.
    return identity(SCHEMA, [event["source"], event["id"], event["kind"], event["data"]])


class FixedSnapshots:
    def __init__(self, raw, certify):
        self.raw = raw
        self.certify = certify
        data = read(raw)
        require(data["guarantee"] == "optimal" and all(s["name"] != LOCKS for s in data["scenarios"]),
                "/task", "fixed optimum without reserved rows", "unsupported")
        self.names = [v["name"] for v in data["variables"]]
        self.current = sha256(raw).hexdigest()
        self.proof = certify(raw, conflict=True)
        RECEIPT.encode(self.proof, "/initial")
        self.manifest = dict(schema=SCHEMA, origin=self.current, initial=self.proof["id"],
                             scope="synthetic", roles=ROLES)
        self.locks = {}

    def _freeze(self, task, data):
        fields(data, "/freeze", ("parent", "point", "variables"))
        best = self.proof["result"]["best"]
        point, names = data["point"], data["variables"]
        require(best is not None and type(point) is list and all(type(x) is int for x in point)
                and point == best["point"], "/point", "current checked decision", "different", "E_STALE")
        require(type(names) is list and names and all(type(v) is str and v in self.names for v in names)
                and len(set(names)) == len(names) and self.locks.keys().isdisjoint(names),
                "/variables", "distinct uncommitted coordinates", "invalid")
        if not self.locks:
            task["scenarios"].append(dict(name=LOCKS, rows=[]))
        rows = task["scenarios"][-1]["rows"]
        for name in names:
            i = self.names.index(name)
            value = point[i]
            self.locks[name] = value
            for sense in ("ge", "le"):
                rows.append(dict(rule=f"v{i}_{sense}", coefficients=[int(v == name) for v in self.names],
                                 sense=sense, rhs=value))

    def apply(self, event):
        kind, data = event["kind"], event["data"]
        require(ROLES.get(kind) == event["source"], "/source", "host role", "invalid", "E_AUTHORITY")
        require(type(data) is dict and data.get("parent") == self.current, "/parent",
                "current snapshot", "stale", "E_STALE")
        task = read(self.raw)
        if kind == "freeze":
            self._freeze(task, data)
        elif kind == "rhs":
            fields(data, "/rhs", ("parent", "scenario", "rule", "value"))
            matches = [r for s in task["scenarios"] if s["name"] == data["scenario"] != LOCKS
                       for r in s["rows"] if r["rule"] == data["rule"]]
            require(len(matches) == 1, "/rule", "one original row", "unavailable")
            matches[0]["rhs"] = data["value"]
        else:
            fields(data, "/price", ("parent", "variable", "value"))
            require(data["variable"] in self.names, "/variable", "declared variable", "unknown")
            task["objective"][self.names.index(data["variable"])] = data["value"]
        raw = json.dumps(task, sort_keys=True, separators=(",", ":")).encode("ascii")
        read(raw)
        proof = self.certify(raw, compare_with=self.raw, conflict=True)
        RECEIPT.encode(proof, "/receipt")
        best = proof["result"]["best"]
        if best is not None:
            require(all(best["point"][self.names.index(k)] == value for k, value in self.locks.items()),
                    "/commitments", "frozen coordinates", "changed")
        self.raw, self.proof, self.current = raw, proof, next_snapshot(event)
        return dict(status="rechecked" if best is not None else "manual", receipt=proof)

    def inspect(self, at):
        return dict(snapshot=self.current, input=self.proof["scope"]["input"], receipt=self.proof["id"],
                    decision=self.proof["result"]["best"], commitments=dict(self.locks),
                    release="withheld")
