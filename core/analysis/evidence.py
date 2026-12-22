"""Finite evidence rooted in the original decision domain, never in a candidate grammar."""
from dataclasses import dataclass
from fractions import Fraction

from core.contracts import violation
from core.math import Diagnostic, canonical, fields, identity
from core.problem.domain import decision_domain


@dataclass(frozen=True)
class Comparison:
    instance: str
    direction: str
    reference: str
    benchmark: object
    optimum: object
    witness: tuple
    total: int
    feasible: int
    status: str
    reason: str = ""

    def report(self):
        return dict(instance=self.instance, direction=self.direction, reference=self.reference,
                    benchmark=canonical(self.benchmark), optimum=canonical(self.optimum),
                    witness={k: canonical(v) for k, v in self.witness} if self.feasible else None,
                    checked=self.total, feasible=self.feasible, status=self.status, reason=self.reason)


def compare(task, instance, *, limit=100000):
    task.contract.require_instance(instance)
    g = task.guarantee
    direction = instance.problem.direction
    sign = 1 if direction == "minimize" else -1
    scope = (instance.id, direction, task.reference_id)
    domain = decision_domain(instance, limit)
    if domain is None:
        return Comparison(*scope, None, None, (), 0, 0, "unknown", "enumeration_limit")
    total, points = domain
    count, optimum, witness, negative = 0, None, (), False
    for point in points:
        row = instance.evaluate(point)
        if not row.feasible:
            continue
        count += 1
        negative |= row.objective < 0
        if optimum is None or sign * row.objective < sign * optimum:
            optimum, witness = row.objective, tuple(point.items())
    if count == 0:
        return Comparison(*scope, None, None, (), total, 0, "empty", "no_feasible_decision")
    base, reason = optimum, ""
    if g.kind == "feasible":
        base = None
    elif g.kind == "nonworse":
        base = instance.evaluate(dict(dict(g.baselines)[instance.id])).objective
    elif g.bound is not None:
        base = g.bound.evaluate(dict(instance.parameters))
        if sign * base > sign * optimum:
            reason = "invalid_bound"
    if not reason and g.kind == "ratio" and (negative or base < 0):
        reason = "nonnegative_domain_required"
    return Comparison(*scope, base, optimum, witness, total, count,
                      "blocked" if reason else "instance_checked", reason)


def assess_point(task, instance, point, *, limit=100000):
    """A point check is not an execution witness."""
    comparison = compare(task, instance, limit=limit)
    row = instance.evaluate(point)
    report = dict(task=task.id, scope="decision_only", comparison=comparison.report(),
                  objective=canonical(row.objective), execution="open", status=comparison.status)
    if not row.feasible:
        return dict(report, status="infeasible_decision")
    if task.guarantee.kind == "feasible":
        return dict(report, status="satisfied")
    if comparison.status != "instance_checked":
        return report
    delta = violation(task.guarantee, row.direction, row.objective, comparison.benchmark)
    return dict(report, violation=canonical(delta), status="violated" if delta > 0 else "satisfied")


def class_lower(task, instance, *, limit=100000):
    """One input can constrain a whole class only through every admissible solution.

    This path is independent of any program. It makes no claim that a matching
    algorithm exists or that the returned lower bound is tight.
    """
    if task.contract.stop == "bounded" or task.guarantee.kind != "ratio":
        raise Diagnostic("E_CLASS_SCOPE", "/contract", "total solution ratio on feasible inputs",
                         [task.contract.stop, task.guarantee.kind])
    c = compare(task, instance, limit=limit)
    report = dict(task=task.id, algorithm_class=task.algorithm_class.id, comparison=c.report(),
                  instance=instance.id, scope="all_feasible_decisions", attainment="open",
                  class_upper="open", tightness="open", status=c.status)
    if c.status != "instance_checked":
        return report
    lhs, rhs = ((c.optimum, c.benchmark) if c.direction == "minimize" else
                (c.benchmark, c.optimum))
    # rho >= 1 is part of the contract. 0 <= rho * 0 imposes no additional bound.
    lower = "no_finite_ratio" if not rhs and lhs else canonical(
        max(Fraction(1), Fraction(lhs, rhs)) if rhs else Fraction(1))
    certificate = dict(schema="orproof.class-floor.v1", task=task.id, instance=instance.id,
                       algorithm_class=task.algorithm_class.id, reference=task.reference_id,
                       comparison=c.report(), lower=lower)
    status = "finite_lower_checked" if task.trust == "exact_finite" else "requires_kernel"
    return dict(report, status=status, lower=lower, certificate=certificate)


def replay_class_lower(task, instance, evidence, *, limit=100000):
    fields(evidence, "/evidence", ("schema", "task", "instance", "algorithm_class",
                                   "reference", "comparison", "lower"))
    expected = class_lower(task, instance, limit=limit)
    if "certificate" not in expected:
        return expected
    for key, value in expected["certificate"].items():
        if identity("evidence-field", value) != identity("evidence-field", evidence[key]):
            raise Diagnostic("E_EVIDENCE", "/evidence/" + key, value, evidence[key])
    return expected
