"""Two identical machines. All problem-specific reasoning stays in this library."""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product

from .contracts import fields, rational
from .model import Model, need
from .derive import policy_lines

FAMILY = "two_machines"
POLICY = "orproof.schedule.v1"
PIVOTS = ("first", "largest")
PREFERENCES = ("light", "pack")
BASELINE = (F(3, 2), F(1))

# This trusted pattern defines exactly which expanded ORP models the lemma covers.
PATTERN = """param n
param p[n]
var m[n] in 0..1
minimize max(sum(p[i]*m[i] for i in range(n)), sum(p[i]*(1-m[i]) for i in range(n)))
"""


def jobs_of(model):
    values = model.env.get("p")
    need(
        values and values[0] == "array" and all(x[0] == "num" and x[1] >= 0 for x in values[1]),
        "E_MODEL: nonnegative jobs required",
    )
    jobs = [x[1] for x in values[1]]
    expected = Model(PATTERN, {"n": len(jobs), "p": jobs})
    need(
        model.sign == 1
        and not model.rules
        and model.box == expected.box
        and model.obj == expected.obj
        and model.env.get("n") == ("num", len(jobs)),
        "E_MODEL: workload requires the two-machine makespan model",
    )
    return jobs


def lower_bound(jobs):
    return max(max(jobs, default=0), (sum(jobs) + 1) // 2)


def within(value, bound, factor):
    return factor.denominator * value <= factor.numerator * bound


def order_jobs(jobs, threshold, pivot):
    need(pivot in PIVOTS, "E_POLICY: invalid pivot")
    bound = lower_bound(jobs)
    order = list(range(len(jobs)))
    large = (i for i in order if not within(jobs[i], bound, threshold))
    first = (
        next(large, None) if pivot == "first" else max(large, key=jobs.__getitem__, default=None)
    )
    if first is not None:
        order.insert(0, order.pop(first))
    return order


def place(jobs, order, rho, preference, job_factor=1):
    need(preference in PREFERENCES, "E_POLICY: invalid preference")
    need(
        len(order) == len(jobs)
        and all(type(i) is int for i in order)
        and set(order) == set(range(len(jobs))),
        "E_PERMUTATION: missing or repeated job",
    )
    bound = lower_bound(jobs)
    loads, plan = [0, 0], [None] * len(jobs)
    choose = min if preference == "light" else max
    for j in order:
        legal = [i for i in (0, 1) if within(loads[i] + job_factor * jobs[j], bound, rho)]
        if not legal:
            raise ValueError(f"E_ENABLED: jobs={jobs} loads={loads} next={j} B={bound}")
        i = choose(legal, key=loads.__getitem__)
        plan[j] = i
        loads[i] += jobs[j]
    return tuple(plan), max(loads)


def schedule(jobs, contract, pivot, preference, job_factor=1):
    need(all(type(p) is int and p >= 0 for p in jobs), "E_DATA: invalid duration")
    rho, threshold = contract
    order = order_jobs(jobs, threshold, pivot)
    plan, value = place(jobs, order, rho, preference, job_factor)
    need(
        len(plan) == len(jobs) and all(type(i) is int and i in (0, 1) for i in plan),
        "E_POINT: expected one machine per job",
    )
    second = sum(p * i for p, i in zip(jobs, plan))
    need(value == max(second, sum(jobs) - second), "E_COST: inconsistent plan")
    need(within(value, lower_bound(jobs), rho), "E_QUALITY: schedule exceeds target")
    return plan, value


def baseline(jobs):
    return schedule(jobs, BASELINE, "first", "light")


@dataclass(frozen=True)
class Policy:
    rho: F
    threshold: F
    pivot: str
    preference: str
    nonworse: bool
    job_factor: int = 1

    @classmethod
    def parse(cls, obj):
        need(type(obj) is dict, "E_SCHEMA: expected policy")
        fields(
            {"job_factor": 1, **obj},
            "schema rho threshold pivot preference nonworse job_factor",
            "policy",
        )
        factor = obj.get("job_factor", 1)
        need(type(factor) is int and factor >= 1, "E_GUARD: invalid job factor")
        need(obj["schema"] == POLICY, "E_SCHEMA: unsupported policy")
        rho, t = rational(obj["rho"]), rational(obj["threshold"])
        need(
            0 <= t <= 1 and all(line.at(t) <= rho for line in policy_lines(factor)),
            "E_POLICY: unverified threshold or cap",
        )
        need(
            obj["pivot"] in PIVOTS
            and obj["preference"] in PREFERENCES
            and type(obj["nonworse"]) is bool,
            "E_POLICY: invalid choice",
        )
        return cls(rho, t, obj["pivot"], obj["preference"], obj["nonworse"], factor)

    def run(self, jobs):
        if self.nonworse:
            original = baseline(jobs)
            if within(original[1], lower_bound(jobs), self.rho):
                return original, False
        return (
            schedule(
                jobs, (self.rho, self.threshold), self.pivot, self.preference, self.job_factor
            ),
            self.nonworse,
        )


def obstruction(rho):
    """Verify the impossibility witness against every assignment, independent of policies."""
    jobs = (2, 2, 2)
    costs = []
    for plan in product((0, 1), repeat=len(jobs)):
        second = sum(x * p for x, p in zip(plan, jobs))
        costs.append(max(second, sum(jobs) - second))
    if not within(min(costs), lower_bound(jobs), rho):
        return {
            "jobs": list(jobs),
            "bound": lower_bound(jobs),
            "optimum": min(costs),
            "costs_in_binary_order": costs,
            "reference": "workload",
        }


def optimum(jobs):
    """Independent reachable-load DP for finite evaluation of small instances."""
    sums = {0}
    for p in jobs:
        sums |= {s + p for s in sums}
    total = sum(jobs)
    return min(max(s, total - s) for s in sums)
