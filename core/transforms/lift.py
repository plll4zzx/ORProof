"""Check each transfer independently before lifting terminal evidence to the original domain."""
from fractions import Fraction
from itertools import product

from core.math import Diagnostic, canonical, fields, identity, scalar
from core.search.intervals import Layout
from core.search.proofs import replay as replay_regions
from .model import Affine, ONE, apply_map, bind

CERT = "orproof.transform-certificate.v1"
REPORT = "orproof.transform-report.v1"
UNSAVED = object()


def number(q):
    return int(q) if isinstance(q, Fraction) and q.denominator == 1 else canonical(q)


def decision(point):
    return {k: canonical(v) for k, v in point.items()} if point is not None else None


class Budget:
    def __init__(self, limit):
        if type(limit) is not int or limit < 1:
            raise Diagnostic("E_BUDGET", "/limit", "positive integer", limit)
        self.limit = limit
        self.used = 0

    def spend(self, n):
        if n > self.limit - self.used:
            raise Diagnostic("E_BUDGET", "/limit", self.limit, self.used+n)
        self.used += n

    def feasible(self, endpoint):
        count = 1
        for a, b in endpoint.box:
            count *= b-a+1
            if count > self.limit-self.used:
                raise Diagnostic("E_BUDGET", "/limit", self.limit, "domain exceeds remaining checks")
        self.spend(count)
        layout = Layout(endpoint.instance, lambda _: None)
        for values in product(*(range(a, b+1) for a, b in endpoint.box)):
            point = layout.unpack(values)
            evaluation = endpoint.instance.evaluate(point)
            if evaluation.feasible:
                yield point, endpoint.sign*evaluation.objective


def check_link(t, index, budget):
    counts, choices = {}, []
    for name, src, dst, rule in (("forward", t.source, t.target, t.forward),
                                ("recovery", t.target, t.source, t.recovery)):
        if rule is None:
            continue
        path = f"/links/{index}/{name}"
        count = 0
        for p, cost in budget.feasible(src):
            count += 1
            if rule.mapping is None:
                for q, value in budget.feasible(dst):
                    if rule.cost(value) <= cost and t.relation.evaluate(t.env(p, q)):
                        choices.append((p, q))
                        break
                else:
                    raise Diagnostic("E_COVERAGE", path, "related feasible witness within bound", decision(p))
                continue
            forward = name == "forward"
            q = apply_map(rule.mapping, t.env(x=p) if forward else t.env(y=p))
            value = dst.evaluate(q)
            if value is None:
                raise Diagnostic("E_FEASIBILITY", path, "feasible image in destination region", decision(q))
            x, y, a, b = (p, q, cost, value) if forward else (q, p, value, cost)
            if not t.relation.evaluate(t.env(x, y)):
                raise Diagnostic("E_RELATION", path, "declared correspondence", [decision(x), decision(y)])
            if (rule.cost(b) > a if forward else a > rule.cost(b)):
                raise Diagnostic("E_COST", path, rule.cost.record(),
                                 dict(x=decision(x), y=decision(y), source=number(a), target=number(b)))
        counts[name] = count
    return dict(id=t.id, checked=counts, requirements=len(t.requires),
                witnesses=[dict(source=decision(p), target=decision(q)) for p, q in choices])


def _terminal(endpoint, evidence, budget):
    sign = endpoint.sign
    if type(evidence) is dict and "region_proof" in evidence:
        fields(evidence, "/target", ("region_proof",))
        if endpoint.box != Layout(endpoint.instance, lambda _: None).root:
            raise Diagnostic("E_SCOPE", "/target", "whole terminal instance for a region proof", endpoint.record())
        report = replay_regions(endpoint.instance, evidence["region_proof"])
        return dict(bound=report["bounds"]["lower" if sign == 1 else "upper"], point=report["point"],
                    infeasible=report["conclusion"] == "infeasible", loss=None)
    fields(evidence, "/target", ("bound", "point", "infeasible", "loss"))
    empty = scalar("Bool", evidence["infeasible"], "/target/infeasible")
    if empty and any(evidence[k] is not None for k in ("bound", "point", "loss")):
        raise Diagnostic("E_CONFLICT", "/target", "infeasible without point or finite bound", evidence)
    if empty or evidence["bound"] is not None:
        bound = None if empty else sign*scalar("Rat", evidence["bound"], "/target/bound")
        for point, cost in budget.feasible(endpoint):
            if empty or cost < bound:
                raise Diagnostic("E_BOUND", "/target", "valid terminal claim",
                                 dict(witness=decision(point), cost=number(sign*cost)))
    return evidence


def _loss(f, r, target_loss, bound, value):
    if not f or not r or f.scale == 0 or bound is None or value is None:
        raise Diagnostic("E_TRANSFER", "/target/loss", "two transfers, positive forward scale, bound and point", None)
    loss = Affine.read(target_loss, "/target/loss")
    if loss.scale < 1 or loss.offset < 0 or value > loss(bound):
        raise Diagnostic("E_LOSS", "/target/loss", "certified affine guarantee against terminal bound", target_loss)
    # g0 <= r(loss(gN*)) and f(gN*) <= g0*, for costs normalized to minimization.
    outer = r.after(loss)
    factor = outer.scale/f.scale
    return Affine(factor, outer.offset-factor*f.offset)


def lift(chain, evidence, *, goal="inspect", limit=100000):
    obligations = [] if goal == "inspect" else chain.obligations(goal)
    budget = Budget(limit)
    links = [check_link(t, i, budget) for i, t in enumerate(chain.links)]
    src, dst = chain.endpoints[0], chain.endpoints[-1]
    f, r = chain.combined("forward"), chain.combined("recovery")
    terminal = _terminal(dst, evidence, budget)
    point, dual = terminal["point"], terminal["bound"]
    bound = None if dual is None else dst.sign*scalar("Rat", dual, "/target/bound")
    value = None if point is None else dst.evaluate(point)
    if point is not None and value is None:
        raise Diagnostic("E_FEASIBILITY", "/target/point", "feasible terminal point in region", point)
    normalized = f(bound) if f and bound is not None else None
    loss = None
    if terminal["loss"] is not None:
        loss = _loss(f, r, terminal["loss"], bound, value)
    path = []
    recovered = primal = None
    if r and point is not None:
        recovered = point
        for t in reversed(chain.links):
            recovered = apply_map(t.recovery.mapping, t.env(y=recovered))
            primal = t.source.evaluate(recovered)
            if primal is None:
                raise Diagnostic("E_FEASIBILITY", "/recovery", t.source.id, decision(recovered))
            path.append(dict(endpoint=t.source.id, point=decision(recovered), objective=number(t.source.sign*primal)))
        if primal > r(value) or normalized is not None and normalized > primal:
            raise Diagnostic("E_CONFLICT", "/recovery", "consistent bounds and recovered objective", number(primal))
    infeasible = f is not None and terminal["infeasible"]
    equivalent = f == r == ONE and src.unit == dst.unit and src.sign == dst.sign
    conclusions = set()
    if equivalent:
        conclusions.add("equivalent")
    if normalized is not None:
        conclusions.add("lower" if src.sign == 1 else "upper")
    if primal is not None:
        conclusions.update(("feasible", "upper" if src.sign == 1 else "lower"))
        if normalized == primal:
            conclusions.add("optimal")
    if infeasible:
        conclusions.add("infeasible")
    if loss:
        conclusions.add("loss")
    if goal != "inspect" and goal not in conclusions:
        raise Diagnostic("E_TRANSFER", "/goal", goal, sorted(conclusions))
    lower, upper = normalized, primal
    if src.sign == -1:
        lower = None if primal is None else -primal
        upper = None if normalized is None else -normalized
    return dict(chain=chain.id, endpoints=[ep.record() for ep in chain.endpoints], links=links,
                goal=goal, obligations=obligations, conclusions=sorted(conclusions),
                forward=f.record() if f else None, recovery=r.record() if r else None,
                normalized_loss=loss.record() if loss else None, target=terminal, path=path,
                bounds=dict(lower=number(lower), upper=number(upper)), point=decision(recovered),
                objective=number(src.sign*primal) if primal is not None else None,
                recovery_bound=number(src.sign*r(value)) if path else None, checks=budget.used)


def verify(instance, plan, evidence, *, unit="cost", box=None, goal="inspect", limit=100000, saved=UNSAVED):
    chain = bind(instance, plan, unit=unit, box=box)
    scope = dict(source=chain.endpoints[0].id, target=chain.endpoints[-1].id, chain=chain.id, goal=goal,
                 terminal=identity("terminal-evidence", evidence))
    certificate = dict(schema=CERT, scope=scope, plan=plan, evidence=evidence)
    if saved is not UNSAVED:
        fields(saved, "/certificate", certificate)
        if identity(CERT, saved) != identity(CERT, certificate):
            raise Diagnostic("E_SCOPE", "/certificate", "current chain, evidence and host goal", "mismatch")
    report = lift(chain, evidence, goal=goal, limit=limit)
    return dict(schema=REPORT, status="instance_checked", certificate=certificate,
                certificate_id=identity(CERT, certificate), result=report,
                trust="python_exact", family="open")


def replay(instance, certificate, *, goal="inspect", unit="cost", box=None, limit=100000):
    fields(certificate, "/certificate", ("schema", "scope", "plan", "evidence"))
    return verify(instance, certificate["plan"], certificate["evidence"], saved=certificate,
                  unit=unit, box=box, goal=goal, limit=limit)
