"""Check source rules, dimensions, units and the snapshot before constructing a model."""
from dataclasses import dataclass
from datetime import datetime
from typing import Tuple

from core.formulations import Rule
from core.math import Diagnostic, fields, identity, scalar

ROLES = ("delivery", "capacity", "deadline", "lock", "procurement", "objective")
UNITS = dict(demand="piece", capacity="piece", baseline="piece", locked="piece",
             purchase_limits="piece", price="CNY/piece", shifts="shift", deadlines="shift")


def _time(value, path):
    try:
        stamp = datetime.fromisoformat(value)
        if stamp.tzinfo is not None:
            return stamp
    except (ValueError, TypeError):
        pass
    raise Diagnostic("E_TIME", path, "ISO 8601 with UTC offset", value)


def _vector(values, n, path):
    if type(values) is not list or len(values) != n:
        raise Diagnostic("E_SHAPE", path, n, len(values) if type(values) is list else type(values).__name__)
    return tuple(scalar("Nat", x, f"{path}/{i}") for i, x in enumerate(values))


def _labels(values, path):
    if (type(values) is not list or not values or not all(type(s) is str and s for s in values)
            or len(set(values)) != len(values)):
        raise Diagnostic("E_LABEL", path, "nonempty distinct labels", values)
    return tuple(values)


@dataclass(frozen=True)
class Snapshot:
    id: str
    name: str
    rules: Tuple[Rule, ...]
    orders: tuple
    buckets: tuple
    demand: tuple
    deadlines: tuple
    shifts: tuple
    baseline: tuple
    locked: tuple
    purchase_limits: tuple
    capacity: tuple
    price: tuple
    authorization: str
    parent: str

    def allowed(self, i, j):
        return self.shifts[j] <= self.deadlines[i]

    @property
    def total(self):
        return sum(self.demand)

    @property
    def proposal(self):
        return self.authorization == "pending"


def snapshot(spec, name):
    fields(spec, "", ("schema", "revision", "roles", "rules", "orders", "buckets", "demand",
                      "deadlines", "shifts", "baseline", "locked", "purchase_limits",
                      "units", "provenance", "scenarios"))
    if spec["schema"] != "orproof.allocation.v1":
        raise Diagnostic("E_SCHEMA", "/schema", "orproof.allocation.v1", spec["schema"])
    if type(spec["revision"]) is not str or not spec["revision"]:
        raise Diagnostic("E_VERSION", "/revision", "revision", spec["revision"])
    fields(spec["roles"], "/roles", ROLES)
    keys = [spec["roles"][role] for role in ROLES]
    if not all(type(k) is str and k for k in keys) or len(set(keys)) != len(ROLES):
        raise Diagnostic("E_RULES", "/roles", "one rule per role", keys)
    fields(spec["rules"], "/rules", keys)
    rules = tuple(Rule.read(k, spec["rules"][k]) for k in keys)
    for role, rule in zip(ROLES, rules):
        hardness = "objective" if role == "objective" else "hard"
        if rule.hardness != hardness:
            raise Diagnostic("E_RULE", "/rules/" + rule.key + "/hardness", hardness, rule.hardness)
    fields(spec["units"], "/units", UNITS)
    for field, unit in UNITS.items():
        if spec["units"][field] != unit:
            raise Diagnostic("E_UNIT", "/units/" + field, unit, spec["units"][field])
    provenance = spec["provenance"]
    fields(provenance, "/provenance", ("kind", "observed_at", "valid_until", "source"))
    if provenance["kind"] not in ("synthetic", "observed", "forecast"):
        raise Diagnostic("E_SOURCE", "/provenance/kind", "synthetic, observed or forecast", provenance["kind"])
    if type(provenance["source"]) is not str or not provenance["source"].strip():
        raise Diagnostic("E_SOURCE", "/provenance/source", "nonempty source", provenance["source"])
    start = _time(provenance["observed_at"], "/provenance/observed_at")
    end = _time(provenance["valid_until"], "/provenance/valid_until")
    orders = _labels(spec["orders"], "/orders")
    buckets = _labels(spec["buckets"], "/buckets")
    m, n = len(orders), len(buckets)
    demand = _vector(spec["demand"], m, "/demand")
    deadlines = _vector(spec["deadlines"], m, "/deadlines")
    shifts = _vector(spec["shifts"], n, "/shifts")
    limits = _vector(spec["purchase_limits"], n, "/purchase_limits")

    def matrix(key):
        rows = spec[key]
        if type(rows) is not list or len(rows) != m:
            raise Diagnostic("E_SHAPE", "/" + key, m, "row count")
        return tuple(_vector(row, n, f"/{key}/{i}") for i, row in enumerate(rows))

    baseline, locked = matrix("baseline"), matrix("locked")
    for i in range(m):
        if sum(baseline[i]) != demand[i]:
            raise Diagnostic("E_BASELINE", f"/baseline/{i}", demand[i], sum(baseline[i]))
        for j in range(n):
            if locked[i][j] > baseline[i][j] or (locked[i][j] and shifts[j] > deadlines[i]):
                raise Diagnostic("E_LOCK", f"/locked/{i}/{j}", "retained feasible baseline", locked[i][j])
    scenarios = spec["scenarios"]

    def scenario(key):
        path = f"/scenarios/{key}"
        if type(scenarios) is not dict or type(key) is not str or key not in scenarios:
            raise Diagnostic("E_SCENARIO", path, "known snapshot", key)
        row = scenarios[key]
        fields(row, path, ("capacity", "price", "authorization", "parent", "as_of"))
        when = _time(row["as_of"], path + "/as_of")
        if not start <= when < end:
            raise Diagnostic("E_STALE", path + "/as_of", "within validity window", row["as_of"])
        capacity = _vector(row["capacity"], n, path + "/capacity")
        price = _vector(row["price"], n, path + "/price")
        return row, capacity, price, when

    row, cap, price, when = scenario(name)
    path = "/scenarios/" + name
    parent = row["parent"]
    base = None
    if parent is None:
        if row["authorization"] != "synthetic" or any(c and l for c, l in zip(cap, limits)):
            raise Diagnostic("E_AUTHORITY", path, "base without purchased capacity", row)
    else:
        base, original, _, created = scenario(parent)
        if (base["parent"] is not None or base["authorization"] != "synthetic" or created > when
                or row["authorization"] != "pending"):
            raise Diagnostic("E_AUTHORITY", path, "pending child of an earlier base", row)
        for j, limit in enumerate(limits):
            if (limit and (original[j] or cap[j] > limit)) or (not limit and cap[j] != original[j]):
                raise Diagnostic("E_PURCHASE", f"{path}/capacity/{j}", limit or original[j], cap[j])
    # Unrelated scenarios can be added without changing this snapshot's identity.
    context = {k: v for k, v in spec.items() if k != "scenarios"}
    key = identity("allocation.snapshot.v1", [context, name, row, base])
    return Snapshot(key, name, rules, orders, buckets, demand, deadlines, shifts, baseline,
                    locked, limits, cap, price, row["authorization"], parent)
