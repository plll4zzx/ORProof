"""Application layer for the first synthesis task family."""
from dataclasses import asdict, dataclass
from itertools import product
from time import perf_counter_ns

from .contracts import Claim, Contract, fields
from .derive import derive, parse_template, policy_lines
from .export import expand
from .feedback import probe, check_trial
from .model import identity, need
from .scheduling import (
    FAMILY,
    POLICY,
    PIVOTS,
    PREFERENCES,
    Policy,
    baseline,
    lower_bound,
    obstruction,
    optimum,
    within,
)
from .search import Line, choices, envelope, rank


@dataclass(frozen=True)
class Task:
    contract: Contract
    lines: tuple
    strategies: tuple
    values: tuple
    training: tuple
    held_out: tuple
    derivation: dict = None
    factor: int = 1

    @classmethod
    def parse(cls, obj, certificate=None):
        need(type(obj) is dict, "E_SCHEMA: expected task")
        automatic = obj.get("schema") == "orproof.task.v2"
        source = "program" if automatic else "conditions"
        fields(obj, f"schema family contract {source} axes evaluation", "task")
        need(
            (automatic or obj["schema"] == "orproof.task.v1") and obj["family"] == FAMILY,
            "E_SCHEMA: expected orproof.task.v1/v2 and two_machines",
        )
        contract = Contract.parse(obj["contract"])
        derivation, factor = None, 1
        if automatic:
            order, factor = parse_template(obj["program"])
            lines, derivation = derive(order, factor, certificate)
        else:
            need(type(obj["conditions"]) is list, "E_CONDITIONS: expected array")
            lines = tuple(Line.parse(row) for row in obj["conditions"])
            required = {line for line in policy_lines() if line.name != "first"}
            need(
                len({line.name for line in lines}) == len(lines) and required <= set(lines),
                "E_CONDITIONS: missing or altered small/large rule",
            )
        axes = obj["axes"]
        fields(axes, "pivot preference", "axes")
        strategies = tuple(choices({k: axes[k] for k in ("pivot", "preference")}))
        need(
            all(s["pivot"] in PIVOTS and s["preference"] in PREFERENCES for s in strategies),
            "E_AXIS: unsupported scheduling choice",
        )
        evaluation = obj["evaluation"]
        fields(evaluation, "values training held_out", "evaluation")
        for key, data in evaluation.items():
            need(
                type(data) is list
                and data
                and all(type(i) is int and i >= 0 for i in data)
                and len(set(data)) == len(data),
                f"E_DATA: expected distinct natural numbers in {key}",
            )
        need(
            set(evaluation["training"]).isdisjoint(evaluation["held_out"]),
            "E_SPLIT: training and held_out overlap",
        )
        return cls(
            contract,
            lines,
            strategies,
            derivation=derivation,
            factor=factor,
            **{k: tuple(v) for k, v in evaluation.items()},
        )

    def cases(self, split):
        for size in getattr(self, split):
            yield from product(self.values, repeat=size)


@dataclass
class Report:
    task_id: str
    status: str
    claims: list
    search: dict
    schema: str = "orproof.report.v1"


def check_result(task, jobs, cost, old, rho):
    reference = lower_bound(jobs) if task.contract.reference == "workload" else optimum(jobs)
    if not within(cost, reference, rho) or (task.contract.nonworse and cost > old):
        return {"jobs": jobs, "cost": cost, "baseline": old, "reference_value": reference}
    return None


def train(task, spec, emit, regression=None):
    policy = Policy.parse(spec)
    checked = {}
    if regression:
        replay = check_trial(regression, expand(policy))
        checked["regression"] = replay["status"]
        if replay["status"] != "instance_verified":
            return {
                "status": "rejected",
                "reason": "trial input unresolved",
                "counterexample": replay.get("counterexample"),
                **checked,
            }
    total = count = retries = 0
    for jobs in task.cases("training"):
        original = baseline(jobs)[1]
        (_, cost), retry = policy.run(jobs)
        failure = check_result(task, jobs, cost, original, policy.rho)
        if failure:
            return {"status": "rejected", "counterexample": failure}
        count += 1
        total += cost
        retries += retry
        if emit:
            emit(
                {
                    "split": "training",
                    "policy": spec,
                    "jobs": jobs,
                    "cost": cost,
                    "baseline": original,
                    "retry": retry,
                }
            )
    return {"status": "eligible", "score": total, "cases": count, "extra_runs": retries, **checked}


def evaluate(task, spec, emit):
    policy = Policy.parse(spec)
    counts = dict(better=0, equal=0, worse=0)
    extra = total = original_total = base_ns = policy_ns = 0
    for jobs in task.cases("held_out"):
        start = perf_counter_ns()
        old = baseline(jobs)[1]
        split = perf_counter_ns()
        (plan, cost), retry = policy.run(jobs)
        end = perf_counter_ns()
        base_ns += split - start
        policy_ns += end - split
        failure = check_result(task, jobs, cost, old, policy.rho)
        if failure:
            return {"counterexample": failure}
        counts["better" if cost < old else "worse" if cost > old else "equal"] += 1
        total += cost
        original_total += old
        extra += retry
        if emit:
            emit(
                {
                    "split": "held_out",
                    "jobs": jobs,
                    "plan": plan,
                    "cost": cost,
                    "baseline": old,
                    "retry": retry,
                    "baseline_ns": split - start,
                    "policy_ns": end - split,
                }
            )
    return {
        **counts,
        "cases": sum(counts.values()),
        "extra_runs": extra,
        "cost_sum": total,
        "baseline_sum": original_total,
        "baseline_ns": base_ns,
        "policy_ns": policy_ns,
    }


def parameters(task, obj):
    rho, interval = envelope(task.lines, task.contract.rho)
    # t=1 implements input order on all admissible jobs.
    if interval and task.derivation and task.derivation["order"] == "input":
        interval = (interval[1], interval[1])
    search = {
        "rho": str(rho),
        "threshold_interval": [str(v) for v in interval] if interval else None,
        "conditions": obj.get("conditions"),
        "strategy_count": len(task.strategies),
        "parameter_rule": "largest admissible threshold at selected rho",
        "objective": "minimize training cost sum, ties in axis order",
    }
    if task.derivation:
        search["derivation"] = task.derivation
        search["conditions"] = [c["conclusion"] for c in task.derivation["cases"]]
    return rho, interval, search


def derive_task(obj, report=None):
    certificate = None
    if report is not None:
        need(
            type(report) is dict and report.get("task_id") == identity(obj),
            "E_SCOPE: derivation belongs to a different task",
        )
        need(
            type(report.get("search")) is dict and type(report["search"].get("derivation")) is dict,
            "E_PROJECTION: missing derivation",
        )
        certificate = report["search"]["derivation"]
    task = Task.parse(obj, certificate)
    need(task.derivation, "E_SCHEMA: derive requires orproof.task.v2")
    _, interval, search = parameters(task, obj)
    expected = {
        "schema": "orproof.derivation.v1",
        "task_id": identity(obj),
        "status": "sufficient" if interval else "unknown",
        "family_proof": "open",
        "contract": obj["contract"],
        "search": search,
    }
    if report is None:
        return expected
    need(identity(expected) == identity(report), "E_PROJECTION: report mismatch")
    return {
        "task_id": identity(obj),
        "status": "verified",
        "scope": "local_derivation",
        "conditions": expected["status"],
        "rho": search["rho"],
        "threshold_interval": search["threshold_interval"],
        "family_proof": "open",
    }


def synthesize(obj, emit=None):
    """Return an auditable report. A family candidate never implies a verified theorem."""
    task = Task.parse(obj)
    goal = task.contract
    rho, interval, search = parameters(task, obj)
    claims = [
        Claim("algorithm.quality", goal.scope, "open", "no complete proof"),
        Claim("implementation.refinement", "implementation", "open", "Python execution"),
    ]
    report = Report(identity(obj), "unknown", claims, search)
    regression = None
    if task.derivation:
        claims.append(
            Claim(
                "projection",
                "local",
                "proved",
                "nonnegative linear combinations under listed premises",
            )
        )
        if not interval or interval[1] < 1:
            search["feedback"] = probe(task, rho)
            regression = search["feedback"].get("data")

    def result(**extra):
        return {
            **asdict(report),
            "contract": obj["contract"],
            "family": FAMILY,
            "evaluation": obj["evaluation"],
            **extra,
        }

    if interval is None:
        witness = obstruction(rho) if goal.reference == "workload" else None
        if witness and (
            goal.scope == "family" or (2 in task.values and 3 in task.training + task.held_out)
        ):
            report.status = "refuted"
            claims[0] = Claim("algorithm.quality", goal.scope, "refuted", "all 8 assignments")
            return result(reason="workload bound obstruction", counterexample=witness)
        return result(reason="empty sufficient threshold interval; requested contract unresolved")

    threshold = interval[1]
    search["threshold"] = str(threshold)
    claims.append(
        Claim("parameter.conditions", "template", "proved", "exact rational inequalities")
    )
    search["checks"] = [
        {"name": line.name, "required_rho": str(line.at(threshold))} for line in task.lines
    ]
    candidates = [
        dict(
            schema=POLICY,
            rho=str(rho),
            threshold=str(threshold),
            nonworse=goal.nonworse,
            **({"job_factor": task.factor} if task.factor != 1 else {}),
            **strategy,
        )
        for strategy in task.strategies
    ]
    best, search["candidates"] = rank(candidates, lambda spec: train(task, spec, emit, regression))
    if best is None:
        return result(reason="finite candidate set exhausted")
    selected = best["policy"]
    for candidate in search["candidates"]:
        if candidate["status"] == "eligible" and candidate is not best:
            candidate["reason"] = (
                "higher training cost"
                if candidate["score"] > best["score"]
                else "tie, later in axis order"
            )
    held = evaluate(task, selected, emit)
    if "counterexample" in held:
        return result(reason="frozen candidate failed held-out check", **held)
    claims.append(
        Claim("selected.execution", "finite", "proved", "all training and held_out inputs replayed")
    )
    if goal.nonworse:
        claims.append(
            Claim("selected.nonworse", "finite", "proved", "compared to original-order light")
        )
        if goal.scope == "family":
            claims.append(Claim("algorithm.nonworse", "family", "open", "no family proof"))
    if goal.scope == "finite":
        claims[0] = Claim("algorithm.quality", "finite", "proved", "complete declared enumeration")
        report.status = "finite_verified"
    else:
        report.status = "candidate"
    return result(selected=selected, held_out=held, training_cases=best["cases"])
