"""Host-owned contracts. No program or result can modify their input domain."""
from dataclasses import dataclass
from fractions import Fraction
from typing import Optional, Tuple

from core.math import Diagnostic, NUMERIC, Term, canonical, elaborate, fields, identity, require_kind, scalar
from core.problem import Instance, Problem
from core.search.neighborhood import Reversals


def choice(value, allowed, path):
    if value not in allowed:
        raise Diagnostic("E_CHOICE", path, list(allowed), value)
    return value


def point_key(instance, point, path):
    declarations = instance.problem.decisions
    fields(point, path, (d.name for d in declarations))
    env = dict(instance.parameters)
    return tuple((d.name, d.bind(point, env, path)) for d in declarations)


@dataclass(frozen=True)
class Guarantee:
    kind: str
    amount: Optional[Fraction] = None
    reference: Optional[str] = None
    bound: Optional[Term] = None
    baselines: tuple = ()
    neighborhood: Optional[Reversals] = None

    def key(self):
        key = [self.kind, canonical(self.amount), self.reference,
               self.bound.key() if self.bound else None, canonical(self.baselines)]
        return key if self.neighborhood is None else key + [self.neighborhood.key()]


@dataclass(frozen=True)
class Contract:
    problem: Problem
    scope: str
    instances: Tuple[Instance, ...]
    actions: str
    stop: str
    steps: Optional[int]
    guarantees: Tuple[Guarantee, ...]

    @property
    def id(self):
        return identity("contract.v1", [self.problem.id, self.scope, [i.id for i in self.instances],
                                        self.actions, self.stop, self.steps,
                                        [g.key() for g in self.guarantees]])

    def require_instance(self, instance):
        if instance.problem.id != self.problem.id:
            raise Diagnostic("E_SUBJECT", "/problem", self.problem.id, instance.problem.id)
        if self.scope != "family" and instance.id not in [i.id for i in self.instances]:
            raise Diagnostic("E_SCOPE", "/data", [i.id for i in self.instances], instance.id)


def _guarantee(problem, instances, spec, path):
    if type(spec) is not dict or "kind" not in spec:
        raise Diagnostic("E_TYPE", path, "guarantee with kind", spec)
    kind = choice(spec["kind"], ("feasible", "optimal", "additive", "ratio", "local", "nonworse"),
                  path + "/kind")
    if kind in ("optimal", "feasible"):
        fields(spec, path, ("kind",))
        return Guarantee(kind)
    if kind == "local":
        if "neighborhood" in spec:
            fields(spec, path, ("kind", "neighborhood"))
            moves = Reversals.read(problem, spec["neighborhood"], path + "/neighborhood")
            return Guarantee(kind, reference="reverse_segment", neighborhood=moves)
        fields(spec, path, ("kind", "hamming"))
        radius = scalar("Nat", spec["hamming"], path + "/hamming")
        if not radius:
            raise Diagnostic("E_RANGE", path + "/hamming", "positive radius", radius)
        return Guarantee(kind, radius, "hamming")
    if kind == "nonworse":
        # One immutable, deterministic reference decision per declared instance.
        fields(spec, path, ("kind", "version", "points"))
        version = spec["version"]
        if type(version) is not str or not version.strip():
            raise Diagnostic("E_VERSION", path + "/version", "baseline version", version)
        if not instances:
            raise Diagnostic("E_SCOPE", path, "fixed inputs for a baseline table", "family")
        table = spec["points"]
        if type(table) is not list or len(table) != len(instances):
            raise Diagnostic("E_COVERAGE", path + "/points", len(instances), "incomplete table")
        rows = []
        for index, (instance, point) in enumerate(zip(instances, table)):
            loc = f"{path}/points/{index}"
            key = point_key(instance, point, loc)
            if not instance.evaluate(dict(key)).feasible:
                raise Diagnostic("E_BASELINE", loc, "feasible reference", point)
            rows.append((instance.id, key))
        return Guarantee(kind, reference=version, baselines=tuple(rows))
    reference = spec.get("reference")
    dual = "lower" if problem.direction == "minimize" else "upper"
    choice(reference, ("optimum", dual), path + "/reference")
    keys = ("kind", "reference", "amount")
    fields(spec, path, keys if reference == "optimum" else (*keys, "bound"))
    amount = scalar("Rat", spec["amount"], path + "/amount")
    minimum = int(kind == "ratio")
    if amount < minimum:
        raise Diagnostic("E_RANGE", path + "/amount", f">= {minimum}", canonical(amount))
    bound = None
    if reference == dual:
        bound = elaborate(spec["bound"], {d.name: d.kind for d in problem.params}, path + "/bound")
        require_kind(bound, NUMERIC)
    return Guarantee(kind, amount, reference, bound)


def declare_contract(problem, spec, instances=()):
    path = "/contract"
    fields(spec, path, ("schema", "scope", "actions", "stop", "steps", "guarantees"))
    choice(spec["schema"], ("orproof.contract.v1",), path + "/schema")
    scope = choice(spec["scope"], ("instance", "finite", "family"), path + "/scope")
    instances = tuple(instances)
    if ((scope == "instance" and len(instances) != 1) or (scope == "finite" and not instances)
            or (scope == "family" and instances)):
        raise Diagnostic("E_SCOPE", path + "/scope", scope, len(instances))
    seen = set()
    for i, instance in enumerate(instances):
        if instance.problem.id != problem.id:
            raise Diagnostic("E_SUBJECT", f"/inputs/{i}", problem.id, instance.problem.id)
        if instance.id in seen:
            raise Diagnostic("E_DUPLICATE", f"/inputs/{i}", "distinct instance", instance.id)
        seen.add(instance.id)
    actions = choice(spec["actions"], ("all", "fixed"), path + "/actions")
    stop = choice(spec["stop"], ("solution", "decision", "bounded"), path + "/stop")
    steps = spec["steps"]
    if stop == "bounded" or steps is not None:
        steps = scalar("Nat", steps, path + "/steps")
    raw = spec["guarantees"]
    if type(raw) is not list or not raw:
        raise Diagnostic("E_TYPE", path + "/guarantees", "nonempty guarantee list", raw)
    guarantees = tuple(_guarantee(problem, instances, g, f"{path}/guarantees/{i}")
                       for i, g in enumerate(raw))
    if stop == "decision" and not any(g.kind == "optimal" for g in guarantees):
        raise Diagnostic("E_GUARANTEE", path + "/guarantees", "optimal for decision", "missing")
    return Contract(problem, scope, instances, actions, stop, steps, guarantees)


def check_preconditions(contract, requires, *, samples=()):
    """Check A => P. A finite sample can never discharge a family obligation."""
    if type(requires) is not list:
        raise Diagnostic("E_TYPE", "/requires", "predicate list", type(requires).__name__)
    symbols = {p.name: p.kind for p in contract.problem.params}
    assumptions = {t.id for t in contract.problem.assumptions}
    samples = tuple(samples)
    for instance in samples:
        contract.require_instance(instance)
    goals = []
    for i, node in enumerate(requires):
        t = elaborate(node, symbols, f"/requires/{i}")
        require_kind(t, ("Bool",))
        goal = dict(path=t.path, predicate=t.id, status="proved")
        if contract.scope == "family":
            if t.id not in assumptions and not (t.op == "literal" and t.value is True):
                goal["status"] = "open"
        for instance in contract.instances or samples:
            if not t.evaluate(dict(instance.parameters)):
                goal.update(status="refuted", instance=instance.id,
                            data={k: canonical(v) for k, v in instance.parameters})
                break
        goals.append(goal)
    status = next((s for s in ("refuted", "open") if any(g["status"] == s for g in goals)), "proved")
    return dict(contract=contract.id, implication="host_domain_implies_requires", status=status, goals=goals)
