"""Post-run exchange of locally checked evidence, in exact original-model units."""
from copy import deepcopy
from dataclasses import dataclass
from math import lcm

from core.backends.portfolio import quality
from core.math import canonical, identity, scalar
from tests.p7.evidence import compare, require


@dataclass(frozen=True)
class Fact:
    """Only a trusted host verifier may issue these, never a deserialized report."""
    instance: str
    work: int
    checks: int
    lower: object = None
    point: object = None
    infeasible: bool = False
    domain: str = "original_global"


def assess(spec, lo, hi):
    """Clear denominators before calling the frozen integer quality rule."""
    eps = scalar("Rat", spec["tolerance"], "/quality/tolerance")
    scale = lcm(1, *(v.denominator for v in (lo,hi) if v is not None))
    if spec["reference"] == "absolute":
        eps *= scale
    else:
        require(lo is None or lo >= 0, "/quality", "relative guarantee needs nonnegative costs")
    checked = quality(dict(spec, tolerance=canonical(eps)),
                      None if lo is None else int(scale*lo),
                      None if hi is None else int(scale*hi))
    return dict(unit=scale, scaled=checked)


def combine(instance, spec, budget, checkers, payloads, *, saved=None):
    """Replay every attempt, even ones after a sufficient guarantee was established.

    The caller supplies the task, budget, roster and checkers independently of
    all archives. A checker takes one inert payload and returns a Fact or raises.
    """
    require(instance.problem.direction == "minimize", "/task", "requires minimization")
    require(type(spec) is dict and set(spec) == {"reference","tolerance"},
            "/quality", "expected reference and tolerance")
    quality(spec, None, None)
    require(type(budget) is dict and set(budget) == {"metric", "limit"} and
            type(budget["metric"]) is str and budget["metric"] and
            type(budget["limit"]) is int and budget["limit"] >= 0, "/budget", "invalid work budget")
    require(type(payloads) is dict and checkers and all(type(k) is str and k for k in checkers)
            and set(payloads) == set(checkers), "/attempts", "missing or unexpected source")
    scope = dict(problem=instance.problem.id, instance=instance.id, direction="minimize",
                 unit="original", quality=deepcopy(spec), budget=deepcopy(budget), order=list(checkers))
    attempts, infeasible = [], []
    providers = dict(lower=None, upper=None)
    lo = hi = decision = None
    for key, check in checkers.items():
        payload = payloads[key]
        ref = identity("attempt", [scope, key, payload])
        fact = check(deepcopy(payload))
        path = "/attempts/"+key
        require(isinstance(fact, Fact) and fact.instance == instance.id,
                path, "expected a checked fact for this original instance")
        require(fact.domain == "original_global", path+"/domain", "local or unconverted bound")
        require(all(type(n) is int and n >= 0 for n in (fact.work, fact.checks)),
                path+"/usage", "invalid work or verification count")
        require(type(fact.infeasible) is bool and
                (not fact.infeasible or (fact.lower is None and fact.point is None)),
                path, "contradictory infeasibility")
        lower = None if fact.lower is None else scalar("Rat", fact.lower, path+"/lower")
        upper = None
        if fact.point is not None:
            value = instance.evaluate(fact.point)
            require(value.feasible, path+"/point", "infeasible original decision")
            upper = scalar("Rat", value.objective, path+"/upper")
        if fact.infeasible:
            infeasible.append(key)
        if lower is not None and (lo is None or lower > lo):
            lo, providers["lower"] = lower, key
        if upper is not None and (hi is None or upper < hi):
            hi, providers["upper"], decision = upper, key, deepcopy(fact.point)
        attempts.append(dict(source=key, evidence=ref, lower=canonical(lower),
                             upper=canonical(upper), infeasible=fact.infeasible,
                             decision=None if upper is None else identity("point", fact.point),
                             work=fact.work, checks=fact.checks))
    work = sum(v["work"] for v in attempts)
    usage = dict(work=work, checks=sum(v["checks"] for v in attempts))
    require(work <= budget["limit"], "/budget", f"used {work}, limit {budget['limit']}")
    require(not (infeasible and hi is not None) and (lo is None or hi is None or lo <= hi),
            "/conflict", f"conflicting original evidence: {attempts}")
    assessment = assess(spec, lo, hi)
    status = ("infeasible" if infeasible else "optimal" if lo is not None and lo == hi else
              "within_bound" if assessment["scaled"]["reached"] else "open")
    pending = [] if status != "open" else [
        key for key,missing in (("feasibility",hi is None), ("global_lower",lo is None),
                                ("quality",hi is not None and lo is not None)) if missing]
    result = dict(schema="orproof.checked-merge.v1", scope=scope, attempts=attempts, usage=usage,
                  providers=providers, infeasibility_sources=infeasible, status=status,
                  lower=canonical(lo), upper=canonical(hi), decision=decision,
                  gap=canonical(hi-lo) if lo is not None and hi is not None else None,
                  quality=assessment, pending=pending)
    if saved is not None:
        compare(saved, result, "/merge")
    return result
