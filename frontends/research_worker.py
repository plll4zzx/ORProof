"""Run candidate exploration, decision enumeration and concrete traces under host limits."""
from core.agent_worker import bind
from core.analysis import class_lower
from core.backends.isolated import child
from core.math import Diagnostic
from core.program import lower
from frontends.schedule_research import _model, _result
from library.concretize import concretize, inspect_point, replay_witness
from library.schedule_search import schedule_queue, schedule_space


def _concretize(task, program, request, deps):
    model = _model(program, task, deps["parent"])
    point = request["point"]
    info = inspect_point(model, point)
    limits = request["limits"]
    if not all(limits.values()):
        return _result("needs_concretization", ["concrete_replay"], interrupted=True, observation=info)
    instance = task.contract.problem.bind(request["inputs"]) if "inputs" in request else None
    # Refined rows are checked above. The witness is a trace of the original program.
    attempt = concretize(program, task, point, instance=instance, **limits)
    if "certificate" not in attempt:
        return _result("needs_concretization", ["concrete_replay"],
                       interrupted=attempt["reason"] == "search_incomplete", observation=info, attempt=attempt)
    checked = replay_witness(program, task, attempt["certificate"], instance=instance,
                             limit=limits["limit"], fuel=limits["fuel"])
    return _result(checked["status"], observation=info, replay=checked)


def _floor(task, program, request, deps):
    instance = task.contract.problem.bind(request["inputs"])
    limit = request["limits"]["limit"]
    if not limit:
        return _result("incomplete", ["enumerate_decisions"], interrupted=True)
    row = class_lower(task, instance, limit=limit)
    return _result(row["status"], ["kernel_lower"] if "certificate" in row else ["enumerate_decisions"],
                   interrupted=row["status"] == "unknown", evidence=row)


def _search(args, task, instances, request):
    space = schedule_space(task, args["source"])
    if space.id != args["space"]:
        raise Diagnostic("E_SCOPE", "/space", space.id, args["space"])
    patches = request["patches"]
    if type(patches) is not list or len(patches) > 15:
        raise Diagnostic("E_BUDGET", "/patches", "at most 15 patches", "invalid")
    limits = request["limits"]
    candidates = limits.pop("candidates")
    # Validate every proposed edit before running any training input. Expansion
    # can only specialize the preprocessing guard, never authorize a new site.
    versions = {space.seed.id: space.seed}
    for patch in patches:
        key = patch.get("base") if type(patch) is dict else None
        if type(key) is not str or key not in versions:
            raise Diagnostic("E_STALE", "/patch/base", "known earlier revision", key)
        new = space.apply(versions[key], patch, writable=set(args["writable"]))
        versions[new.id] = new
    if not all(limits.values()):
        return _result("incomplete", ["synthesize"], interrupted=True)
    queue = schedule_queue(space, instances, patches, **limits)
    checkpoint, revisions = queue.run(candidates)
    for key in revisions.keys() - versions.keys():
        child = revisions[key]
        space.apply(revisions[child.parent], child.patch, writable=set(args["writable"]))
    pending = [x["revision"]["id"] for x in checkpoint["pending"]]
    for record in checkpoint["records"]:
        expansion = record["expansion"] or {}
        if record["status"] == "open" or expansion.get("diagnostic", {}).get("code") == "E_BUDGET":
            pending.append(record["revision"]["id"])
    return _result("paused" if pending else "screened", pending, interrupted=bool(pending),
                   checkpoint=checkpoint, family="open")


def execute(args, now, checkpoint):
    try:
        task, cases = bind(args["spec"])
        program = lower(task.contract.problem, args["source"])
        if task.id != args["task"] or program.id != args["program"]:
            raise Diagnostic("E_SCOPE", "/worker", "frozen task and program", task.id)
        request = args["request"]
        for key in ("wall_ms", "memory_bytes"):
            del request["limits"][key]
        if request["op"] == "synthesize":
            result = _search(args, task, cases, request)
        else:
            action = {"concretize": _concretize, "class_lower": _floor}[request["op"]]
            result = action(task, program, request, args["dependencies"])
        checkpoint(dict(result=result))
    except Diagnostic as exc:
        checkpoint(dict(error=exc.record()))


if __name__ == "__main__":
    raise SystemExit(child(execute))
