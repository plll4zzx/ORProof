"""Reconstruct the host and re-execute each regression input in an isolated process."""
from core.analysis import declare_analysis
from core.backends.isolated import child
from core.contracts import declare_contract
from core.math import Diagnostic, identity
from core.problem import declare
from core.program import explore, lower, replay, run


def bind(spec):
    model = declare(spec["problem"])
    cases = tuple(model.bind(values) for values in spec["data"])
    raw = spec["contract"]
    host = declare_contract(model, raw, () if type(raw) is dict and raw.get("scope") == "family" else cases)
    task = declare_analysis(host, spec["analysis"])
    for case in cases:
        host.require_instance(case)
    return task, cases


def _case(task, program, case, raw, limits):
    search = explore(program, task, case, **limits)
    leaves = search["executions"]
    replay_limits = {k: limits[k] for k in ("fuel", "limit")}
    selected = run(program, task, case, **replay_limits)
    record = dict(input=raw, instance=case.id, status=search["status"], coverage=search["coverage"],
                  paths=len(leaves), frontier=search["frontier"], digest=identity("exploration", search),
                  default=dict(actions=selected["actions"], counts=selected["counts"],
                               status=selected["status"], digest=identity("trace", selected)))
    failed = next((x for x in (*leaves, selected) if x["status"] == "counterexample"), None)
    if failed is not None:
        record["status"] = "counterexample"
    if failed is None:
        failed = next((x for x in (*leaves, selected) if x["status"] != "execution_checked"), None)
        if failed is not None and record["status"] == "instance_checked":
            record["status"] = failed["status"]
    if failed is not None:
        witness = replay(program, task, case, failed, **replay_limits)
        last = witness["trace"][-1] if witness["trace"] else None
        path = None
        if last:
            proc = next(p for p in program.procedures if p.name == last["procedure"])
            path = proc.blocks[last["block"]].path
        detail = witness.get("diagnostic", {})
        record["witness"] = dict(input=raw, actions=witness["actions"], status=witness["status"],
                                 digest=identity("trace", witness), source=detail.get("path", path),
                                 diagnostic=detail, exit=witness.get("exit"), step=last)
    return record


def execute(request, now, checkpoint):
    spec = request["spec"]
    task, cases = bind(spec)
    program = lower(task.contract.problem, request["source"])
    if task.id != request["task"] or program.id != request["program"]:
        raise Diagnostic("E_SCOPE", "/worker", "frozen task and program", task.id)
    rows = []
    for case, raw in zip(cases, spec["data"]):
        rows.append(_case(task, program, case, raw, request["limits"]))
        checkpoint(dict(task=task.id, program=program.id, cases=rows))


if __name__ == "__main__":
    raise SystemExit(child(execute))
