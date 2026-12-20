"""Synthetic B14 host. No event or optimization result has external release authority."""
from dataclasses import replace
from datetime import datetime

from core.decision import label, natural, require
from core.math import fields, identity
from .data import snapshot
from .model import formulate, original

OBJECTIVES = ["cost", "moved"]
SOURCES = dict(observe=("supply",), plan=("planner",), grant=("dispatch", "procurement"),
               revoke=("dispatch", "procurement"), adopt=("host",), timeout=("host",),
               freeze=("host",), complete=("floor",))


def _matrix(flat, n):
    return tuple(tuple(flat[j:j+n]) for j in range(0, len(flat), n))


def _tighter(old, new):
    """Same objective and demand; every new feasible allocation was feasible before."""
    return (all(getattr(old, k) == getattr(new, k) for k in
                ("orders", "buckets", "shifts", "deadlines", "demand", "baseline", "price",
                 "purchase_limits", "rules", "parent", "name"))
            and all(a >= b for a, b in zip(old.capacity, new.capacity))
            and all(a <= b for r, s in zip(old.locked, new.locked) for a, b in zip(r, s)))


def _solve(s, prior=None):
    root = original(s)
    retained = None
    if prior and prior["status"] == "optimal" and _tighter(prior["snapshot"], s):
        retained = dict(plan=prior["id"], lower=prior["score"])
        point = prior["point"]
        result = root.evaluate(point)
        if result["feasible"] and list(result["score"]) == prior["score"]:
            return dict(status="optimal", point=point, score=prior["score"], root=root.id,
                        method="retained_bound", retained=retained, snapshot=s.id)
    _, exact, _ = formulate(s)
    receipt = exact.candidate()
    verified = exact.replay(receipt)
    proof = dict(snapshot=s.id, root=root.id, method="exact_flow", status=verified["original_status"],
                 retained=retained, certificate=receipt)
    if verified["original_status"] == "optimal":
        recovered = verified["recovery"]
        proof.update(point=recovered["point"], score=list(recovered["score"]))
    else:
        proof["shortage"] = verified["encoded"]["shortage"]
    return proof


class Dispatch:
    def __init__(self, task):
        require(task.get("provenance", {}).get("kind") == "synthetic", "/provenance",
                "synthetic replay only", "unsupported")
        self.task = task
        self.manifest = dict(schema="orproof.dispatch.v1", objectives=OBJECTIVES,
                             context=identity("allocation.context", {k: v for k, v in task.items()
                                                                     if k != "scenarios"}))
        self.history = {}
        self.plans = {}
        self.adoptions = {}
        self.grants = {}
        self.used = set()
        self.active = None
        self.baseline = None
        self.locked = None
        self.done = None
        self.facts = []

    def _seconds(self, stamp):
        epoch = datetime.fromisoformat(self.task["provenance"]["observed_at"])
        return (datetime.fromisoformat(stamp)-epoch).total_seconds()

    @property
    def current(self):
        return self.history[max(self.history)] if self.history else None

    def _view(self):
        return identity("allocation.visible.v1", [self.current["revision"], self.facts])

    def _visible(self, name):
        s = self.current["cases"][name]
        return replace(s, baseline=self.baseline, locked=self.locked,
                       id=identity("allocation.live.v1", [s.id, self._view()]))

    def _intervals(self):
        keys = sorted(self.history)
        result = []
        for i, key in enumerate(keys):
            row = self.history[key]
            end = row["until"]
            if i+1 < len(keys):
                end = min(end, keys[i+1][0])
            if key[0] < end:
                result.append(dict(start=key[0], stop=end, version=key[1], case=row["base"],
                                   revision=row["revision"]))
        return result

    def _corrections(self, row, start, end):
        # Only recheck proposals issued during the corrected interval. Retain
        # commitments as they were then; do not inject today's execution facts.
        results = []
        for name, plan in self.plans.items():
            if not start <= plan["issued"] < end:
                continue
            prior = plan["snapshot"]
            corrected = row["cases"].get(plan["case"], row["cases"][row["base"]])
            corrected = replace(corrected, baseline=prior.baseline, locked=prior.locked,
                                id=identity("allocation.correction.v1", [prior.id, row["revision"]]))
            audit = original(corrected).evaluate(plan["point"]) if plan["point"] is not None else None
            results.append(dict(plan=name, prior=prior.id, case=corrected.name,
                                expired=plan["issued"] >= row["until"], audit=audit))
        return results

    def _observe(self, event):
        data, at = event["data"], event["at"]
        fields(data, "/observe", ("case", "repairs", "effective", "version", "until"))
        when = natural(data["effective"], "/effective")
        version = natural(data["version"], "/version")
        until = natural(data["until"], "/until")
        require(when <= at and when < until, "/effective", "observed and nonempty interval", when)
        key = when, version
        require(key not in self.history, "/version", "unique effective time and version", key)
        base = label(data["case"], "/case")
        offers = data["repairs"]
        require(type(offers) is list, "/repairs", "visible offers", offers)
        cases = {}
        for name in [base, *offers]:
            label(name, "/case")
            require(name not in cases, "/case", "distinct cases", name)
            s = snapshot(self.task, name)
            require(s.parent == (None if name == base else base), "/parent", base, s.parent)
            issued = self.task["scenarios"][name]["as_of"]
            require(self._seconds(issued) <= when, "/as_of", "already visible", issued)
            cases[name] = s
        require(until <= self._seconds(self.task["provenance"]["valid_until"]),
                "/until", "inside source validity", until)
        if not self.history:
            s = cases[base]
            self.baseline, self.locked = s.baseline, s.locked
            self.done = [[0]*len(s.buckets) for _ in s.orders]
        old = max(self.history, default=None)
        revision = identity("observed.allocation.v1", [data, [s.id for s in cases.values()]])
        self.history[key] = dict(base=base, cases=cases, until=until, revision=revision)
        # Each observation is a full replacement. Only the interval ending at
        # the next effective replacement changes when an earlier one arrives.
        successor = min((k[0] for k in self.history if k > key), default=at+1)
        return dict(status="observed", revision=revision, superseded=old is not None and key < old,
                    interval=[when, min(until, successor) if old and key < old else until],
                    corrections=self._corrections(self.history[key], when, successor), visible=list(cases))

    def _plan(self, event):
        data, at = event["data"], event["at"]
        fields(data, "/plan", ("case", "objectives", "budget"))
        name = label(data["case"], "/case")
        deadline = at+natural(data["budget"], "/budget")
        if not self.current or name not in self.current["cases"]:
            return dict(status="withheld", reasons=["not_visible"])
        if at >= self.current["until"]:
            return dict(status="withheld", reasons=["expired_snapshot"])
        if data["objectives"] != OBJECTIVES:
            return dict(status="withheld", reasons=["objective_mismatch"])
        s = self._visible(name)
        base = dict(id=event["id"], case=name, view=self._view(), snapshot=s.id, issued=at,
                    deadline=deadline, objectives=OBJECTIVES, parent=s.parent)
        parent = None
        if at >= deadline:
            proof = dict(status="timeout")
        else:
            if s.proposal:
                parent = _solve(self._visible(s.parent))
                if parent["status"] != "infeasible":
                    return dict(status="withheld", reasons=["parent_not_infeasible"], original=parent)
            previous = next((p for p in reversed(self.plans.values()) if p["status"] == "optimal"
                             and p["case"] == name), None)
            proof = _solve(s, previous)
        reply = dict(**base, status=proof["status"], original=parent, proof=proof)
        digest = identity("allocation.proposal.v1", reply)
        self.plans[event["id"]] = dict(reply, snapshot=s, digest=digest, point=proof.get("point"),
                                       score=proof.get("score"))
        return dict(reply, digest=digest)

    def _permission(self, event):
        data = event["data"]
        granting = event["kind"] == "grant"
        fields(data, "/permission", ("plan", "digest", "until") if granting else ("plan", "digest"))
        name = label(data["plan"], "/plan")
        p = self.plans.get(name)
        role = event["source"]
        if not p or p["digest"] != data["digest"] or p["status"] != "optimal":
            return dict(status="withheld", reasons=["unbound_grant"])
        key = name, role
        if not granting:
            self.grants.pop(key, None)
            return dict(status="revoked", plan=name, role=role)
        until = natural(data["until"], "/until")
        if not event["at"] < until <= self.current["until"] or p["view"] != self._view():
            return dict(status="withheld", reasons=["invalid_grant_window"])
        self.grants[key] = dict(id=event["id"], until=until, digest=p["digest"])
        return dict(status="granted", plan=name, role=role, until=until)

    def _check(self, p, at, *, continuing=False, request=None):
        reasons = []
        if at >= self.current["until"]:
            reasons.append("expired_snapshot")
        if p["view"] != self._view():
            reasons.append("stale_snapshot")
        if not continuing and at >= p["deadline"]:
            reasons.append("timed_out")
        if p["status"] != "optimal" or p["objectives"] != OBJECTIVES:
            reasons.append("missing_full_optimum")
        permissions = {}
        for role in (["dispatch", "procurement"] if p["parent"] else ["dispatch"]):
            grant = self.grants.get((p["id"], role))
            if not grant or grant["digest"] != p["digest"] or at >= grant["until"]:
                reasons.append("missing_"+role)
            else:
                permissions[role] = grant["id"]
        audit = None
        if p["point"] is not None:
            case = p["case"] if p["case"] in self.current["cases"] else self.current["base"]
            s = self._visible(case)
            audit = original(s).evaluate(p["point"])
            if not audit["feasible"]:
                reasons.append("infeasible_now")
            if list(audit["score"]) != p["score"]:
                reasons.append("score_changed")
        check = dict(plan=p["id"], digest=p["digest"], reasons=reasons, audit=audit, approvals=permissions)
        if request:
            # Record the evidence before the decision. Lean recomputes the
            # temporal and authorization conditions independently of reasons.
            dispatch = self.grants.get((p["id"], "dispatch"), {})
            purchase = self.grants.get((p["id"], "procurement"), {})
            def scope(view, case):
                return identity("allocation.decision-scope.v1", [view, case])

            check["gate"] = dict(now=at, validTo=self.current["until"], deadline=request["deadline"],
                                 current=scope(self._view(), p["case"]), planned=scope(p["view"], p["case"]),
                                 requested=scope(request["view"], request["case"]),
                                 proposal=p["digest"], fallback=continuing,
                                 dispatchFor=dispatch.get("digest", ""), dispatchUntil=dispatch.get("until", 0),
                                 needsPurchase=p["parent"] is not None,
                                 purchaseFor=purchase.get("digest", ""), purchaseUntil=purchase.get("until", 0),
                                 full=p["status"] == "optimal" and p["objectives"] == OBJECTIVES,
                                 feasible=bool(audit and audit["feasible"]), score=p["score"] or [],
                                 checked=list(audit["score"]) if audit else [])
        return check

    def _decide(self, event):
        data, at = event["data"], event["at"]
        fields(data, "/decision", ("plan",))
        name = label(data["plan"], "/plan")
        p = self.plans.get(name)
        if not p:
            return dict(status="withheld", reasons=["unknown_plan"])
        if name in self.used:
            return dict(status="withheld", reasons=["already_processed"])
        if event["kind"] == "timeout":
            if at < p["deadline"]:
                return dict(status="withheld", reasons=["not_timed_out"])
            self.used.add(name)
            if self.active is None:
                return dict(status="manual", reasons=["no_prior_adoption"])
            check = self._check(self.plans[self.active], at, continuing=True, request=p)
            if p["view"] != self._view():
                check["reasons"].append("obsolete_request")
            if p["case"] != self.plans[self.active]["case"]:
                check["reasons"].append("different_task")
            return dict(status="manual" if check["reasons"] else "continue_previous",
                        timed_out=name, **check)
        check = self._check(p, at, request=p)
        if check["reasons"]:
            return dict(status="withheld", **check)
        self.active = name
        self.used.add(name)
        self.adoptions[event["id"]] = name
        return dict(status="simulated_adoption", **check)

    def _feedback(self, event):
        data = event["data"]
        fields(data, "/feedback", ("adoption", "order", "bucket", "quantity"))
        adoption = label(data["adoption"], "/adoption")
        require(adoption in self.adoptions, "/adoption", "prior simulated decision", adoption)
        p = self.plans[self.adoptions[adoption]]
        s = p["snapshot"]
        require(data["order"] in s.orders and data["bucket"] in s.buckets,
                "/feedback", "known coordinates", data)
        i, j = s.orders.index(data["order"]), s.buckets.index(data["bucket"])
        q = natural(data["quantity"], "/quantity")
        plan = _matrix(p["point"]["x"], len(s.buckets))
        locks = [list(r) for r in self.locked]
        if event["kind"] == "complete":
            self.done[i][j] += q
            q = self.done[i][j]
        else:
            require(self.active == p["id"] and not self._check(p, event["at"], continuing=True)["reasons"],
                    "/freeze", "current decision", p["id"])
        require(q <= plan[i][j], "/quantity", "within the adopted allocation", q)
        locks[i][j] = max(locks[i][j], q)
        self.locked = tuple(map(tuple, locks))
        self.baseline = _matrix(self.plans[self.active]["point"]["x"], len(s.buckets))
        self.facts.append(identity("allocation.fact.v1", event))
        return dict(status="recorded", adoption=adoption, order=data["order"], bucket=data["bucket"],
                    completed=self.done[i][j], frozen=locks[i][j])

    def apply(self, event):
        kind = event["kind"]
        require(event["source"] in SOURCES.get(kind, ()), "/source", "host role for event", kind, "E_AUTHORITY")
        if kind == "observe":
            return self._observe(event)
        if kind == "plan":
            return self._plan(event)
        if kind in ("grant", "revoke"):
            return self._permission(event)
        if kind in ("adopt", "timeout"):
            return self._decide(event)
        return self._feedback(event)

    def inspect(self, at):
        if not self.current:
            return dict(view=None, eligible=False)
        check = self._check(self.plans[self.active], at, continuing=True) if self.active else None
        return dict(view=self._view(), base=self.current["base"], until=self.current["until"],
                    expired=at >= self.current["until"], last=self.active, current_check=check,
                    eligible=bool(check and not check["reasons"]), locked=self.locked,
                    completed=self.done, baseline=self.baseline, intervals=self._intervals())
