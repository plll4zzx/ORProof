"""An abstract violation is a reconstruction request, never a program counterexample."""
from core.math import Diagnostic, canonical, fields, identity, scalar
from core.program import explore, replay
from .performance import analysis_model
from .schedule_model import VARIABLES

SCHEMA = "orproof.schedule-witness.v1"


def inspect_point(model, point):
    fields(point, "/point", ("branch", *VARIABLES))
    branch = next((b for b in model.branches if b.name == point["branch"]), None)
    if not branch:
        raise Diagnostic("E_BRANCH", "/point/branch", [b.name for b in model.branches], point["branch"])
    values = {k: scalar("Nat", point[k], "/point/"+k) for k in VARIABLES}
    for row in branch.rows:
        if row.evaluate(values) < 0:
            raise Diagnostic("E_REGION", "/point/"+row.name, row.record(), point)
    gap = -branch.goal.evaluate(values)/model.subject["scale"]
    return dict(status="needs_concretization", model=model.id, point=point, abstract_gap=canonical(gap),
                counterexample=False, scope="abstract", family="open")


def _appears(program, task, model, instance, execution, point):
    """Read the chosen job and updated machine from the replayed typed assignments."""
    inputs = dict(instance.parameters)
    base = task.guarantee.bound.evaluate(inputs)
    score = instance.evaluate(execution["output"]["point"]).objective
    if point["base"] != base or point["z"] != score:
        return None
    if inputs["n"] == 0 or base == 0:
        if point["branch"] == ("empty" if inputs["n"] == 0 else "zero"):
            return dict(step=None, machine=None, job=None)
        return None
    threshold = scalar("Rat", model.subject["threshold"], "/threshold")
    loads = [0, 0]
    main = program.procedures[0]
    i = 0
    for index, event in enumerate(execution["trace"]):
        if event["procedure"] != main.name or event["block"] != model.subject["flow"]["roles"]["place"]:
            continue
        (_, j, machine), (_, side, z), (_, _, tick) = event["assignments"]
        a, b = loads
        q = inputs["p"][j]
        if (side != machine or tick != i+1 or machine not in (0, 1)
                or z != loads[machine]+q or execution["actions"][i] != machine):
            return None
        tag = ("first" if i == 0 else "small" if q <= threshold*base else
               "largeLeft" if a > threshold*base else "largeRight")
        if point == dict(branch=tag, base=base, a=a, b=b, q=q, z=z):
            return dict(step=index, job=j, machine=machine)
        loads[machine] = z
        i += 1
    return None


def _evidence(program, task, model, instance, execution, info):
    if execution["status"] not in ("execution_checked", "counterexample") or "violation" not in execution:
        return None
    occurrence = _appears(program, task, model, instance, execution, info["point"])
    if occurrence is None:
        return None
    # The execution checker recomputes the original objective and reference separately.
    gap = scalar("Rat", execution["violation"], "/violation")
    if gap != scalar("Rat", info["abstract_gap"], "/abstract_gap"):
        raise Diagnostic("E_DOMINATION", "/violation", info["abstract_gap"], execution["violation"])
    cert = dict(schema=SCHEMA, model=model.id, point=info["point"], occurrence=occurrence,
                inputs={k: canonical(v) for k, v in instance.parameters}, execution=execution,
                reference=task.reference_id, violation=canonical(gap))
    return dict(info, status="counterexample" if gap > 0 else "realized",
                scope="single_execution", counterexample=gap > 0, certificate=cert)


def concretize(program, task, point, *, instance=None, paths=1000, limit=100000, fuel=100000):
    model = analysis_model(program, task)
    info = inspect_point(model, point)
    if instance is None:
        # A constructive guess only. Failure does not rule out other inputs.
        tag = point["branch"]
        jobs = ([] if tag == "empty" else [0] if tag == "zero" else
                [point["q"]] if tag == "first" else [point[k] for k in ("a", "b", "q")])
        instance = task.contract.problem.bind(dict(n=len(jobs), p=jobs))
    runs = explore(program, task, instance, paths=paths, limit=limit, fuel=fuel)
    for execution in runs["executions"]:
        result = _evidence(program, task, model, instance, execution, info)
        if result:
            return result
    return dict(info, tried=instance.id, explored=len(runs["executions"]), frontier=runs["frontier"],
                reason="search_incomplete" if runs["coverage"] == "open" else "no_match_on_this_input")


def replay_witness(program, task, saved, *, instance=None, limit=100000, fuel=100000):
    model = analysis_model(program, task)
    fields(saved, "/witness", ("schema", "model", "point", "occurrence", "inputs", "execution",
                              "reference", "violation"))
    if saved["schema"] != SCHEMA or saved["model"] != model.id or saved["reference"] != task.reference_id:
        raise Diagnostic("E_SCOPE", "/witness", model.id, saved["model"])
    info = inspect_point(model, saved["point"])
    restored = task.contract.problem.bind(saved["inputs"])
    if instance is not None and instance.id != restored.id:
        raise Diagnostic("E_SCOPE", "/witness/inputs", instance.id, restored.id)
    run = replay(program, task, restored, saved["execution"], limit=limit, fuel=fuel)
    result = _evidence(program, task, model, restored, run, info)
    if not result or identity(SCHEMA, result["certificate"]) != identity(SCHEMA, saved):
        raise Diagnostic("E_EVIDENCE", "/witness", "exact trace projection", "mismatch")
    return result
