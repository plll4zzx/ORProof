"""Use reachable failures of an unpromoted trial as regression inputs during search."""
from fractions import Fraction as F
from itertools import islice

from .export import expand
from .model import Model, need
from .runtime import execute
from .scheduling import PATTERN, Policy
from .vc import compile_program


def check_trial(data, source):
    model = Model(PATTERN, data)
    program = compile_program(model, source)
    result = execute(model, program)
    if result["status"] == "refuted":
        replay = execute(model, program, "replay", witness=result["counterexample"])
        need(replay["status"] == "reproduced", "E_REPLAY: trial did not reproduce")
    return result


def probe(task, rho, budget=128):
    """t=1 never promotes. Search only training inputs, with a bounded probe."""
    policy = Policy(
        rho, F(1), **task.strategies[0], nonworse=task.contract.nonworse, job_factor=task.factor
    )
    source = expand(policy)
    summary = {
        "trial_threshold": "1",
        "split": "training",
        "limit": budget,
        "checked": 0,
        "status": "no_witness_in_probe",
    }
    for jobs in islice(task.cases("training"), budget):
        if not jobs:
            continue
        data = {"n": len(jobs), "p": list(jobs)}
        result = check_trial(data, source)
        summary["checked"] += 1
        if result["status"] == "unknown":
            return {**summary, "status": "unknown", "reason": result["reason"]}
        if result["status"] == "refuted":
            return {
                **summary,
                "status": "reproduced",
                "data": data,
                "program": source,
                "counterexample": result["counterexample"],
                "failed": result["failed"],
            }
    return summary
