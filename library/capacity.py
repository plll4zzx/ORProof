"""Recover complete resource neighborhoods from declared eligibility, not observed routes."""
from dataclasses import dataclass

from core.math import Diagnostic, fields, identity, scalar


@dataclass(frozen=True)
class Capacity:
    subject: str
    requests: tuple
    regular: tuple
    reserve: tuple
    eligible: tuple

    @classmethod
    def read(cls, spec):
        fields(spec, "", ("schema", "requests", "regular", "reserve", "eligible"))
        if spec["schema"] != "orproof.capacity.v1":
            raise Diagnostic("E_SCHEMA", "/schema", "orproof.capacity.v1", spec["schema"])

        def amounts(key):
            obj = spec[key]
            if type(obj) is not dict or any(type(k) is not str or not k for k in obj):
                raise Diagnostic("E_TYPE", "/" + key, "named quantities", obj)
            return tuple(sorted((k, scalar("Nat", v, f"/{key}/{k}")) for k, v in obj.items()))

        requests, regular, reserve = map(amounts, ("requests", "regular", "reserve"))
        resources = set(dict(regular + reserve))
        if len(resources) != len(regular) + len(reserve):
            raise Diagnostic("E_DUPLICATE", "/reserve", "disjoint resources", "overlap")
        fields(spec["eligible"], "/eligible", dict(requests))
        routes = []
        for k, _ in requests:
            dest = spec["eligible"][k]
            if (type(dest) is not list or any(type(v) is not str or v not in resources for v in dest)
                    or len(set(dest)) != len(dest)):
                raise Diagnostic("E_ROUTES", f"/eligible/{k}", sorted(resources), dest)
            routes.append((k, tuple(sorted(dest))))
        return cls(identity("capacity.v1", [requests, regular, reserve, routes]),
                   requests, regular, reserve, tuple(routes))

    @classmethod
    def from_snapshot(cls, s):
        regular, reserve = [], []
        for j, bucket in enumerate(s.buckets):
            (reserve if s.purchase_limits[j] else regular).append((bucket, s.capacity[j]))
        return cls(s.id, tuple(zip(s.orders, s.demand)), tuple(regular), tuple(reserve),
                   tuple((order, tuple(b for j, b in enumerate(s.buckets) if s.allowed(i, j)))
                         for i, order in enumerate(s.orders)))

    def select(self, group, *, claimed=None):
        demand = dict(self.requests)
        if (not group or any(type(k) is not str or k not in demand for k in group)
                or len(set(group)) != len(group)):
            raise Diagnostic("E_GROUP", "/group", list(demand), group)
        group = tuple(sorted(group))
        routes = dict(self.eligible)
        neighbors = tuple(sorted({j for k in group for j in routes[k]}))
        if claimed is not None and tuple(sorted(claimed)) != neighbors:
            raise Diagnostic("E_NEIGHBORHOOD", "/resources", neighbors, claimed)
        d = sum(demand[k] for k in group)
        c = sum(value for j, value in self.regular if j in neighbors)
        return Selection(self, group, neighbors, d, c)


@dataclass(frozen=True)
class Selection:
    context: Capacity
    group: tuple
    neighbors: tuple
    demand: int
    regular: int

    @property
    def id(self):
        return identity("selection.v1", [self.context.subject, self.group, self.neighbors])

    @property
    def floor(self):
        return max(0, self.demand - self.regular)

    def facts(self):
        key = (self.context.subject, self.id)
        return [("delivery", *key, self.demand), ("regular_capacity", *key, self.regular),
                ("complete_neighborhood", *key)]

    def goal(self):
        return ("reserve_floor", self.context.subject, self.id)

    def match(self, catalog, *, absent=()):
        env = {"$p": self.context.subject, "$s": self.id, "$d": self.demand, "$c": self.regular}
        return catalog.bind_lemma("reserve_floor@1", "capacity.v1", "reserveFloor",
                                  self.facts(), self.goal(), env, absent=absent)

    def propose(self):
        """Generate obligations only. A separate kernel replay must establish the lemma."""
        ctx = self.context
        pending = [dict(kind="delivery", request=i, demand=dict(ctx.requests)[i],
                        eligible=dict(ctx.eligible)[i]) for i in self.group]
        pending += [dict(kind="upper", resource=j, capacity=value)
                    for j, value in ctx.regular if j in self.neighbors]
        pending.append(dict(kind="sum_and_compare", demand=self.demand, regular=self.regular,
                            target=self.floor))
        return dict(method="aggregate_capacity@1", subject=ctx.subject, selection=self.id,
                    editable=["auxiliary_inequalities"], pending=pending, status="proposal_only",
                    combine="reserve_floor@1")
