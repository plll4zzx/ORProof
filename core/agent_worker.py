"""Reconstruct the host and re-execute each regression input in an isolated process."""
from core.analysis import declare_analysis
from core.backends.isolated import child
from core.contracts import declare_contract
from core.math import Diagnostic, identity
from core.problem import declare
from core.program import explore, lower, replay, run
from core.program.runtime import _execution as execute_path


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
        if last and detail.get("code") == "E_RANK" and last["op"] == "while":
            # Keep only the choices in the failing iteration of this frame.
            choices = []
            for event in reversed(witness["trace"][:-1]):
                if event["depth"] != last["depth"] or event["procedure"] != last["procedure"]:
                    continue
                if event["block"] == last["block"]:
                    break
                if event["op"] == "choose" and "action" in event:
                    choices.append(dict(path=proc.blocks[event["block"]].path,
                                        action=event["action"], allowed=event["allowed"]))
                    if len(choices) == 8:
                        break
            record["witness"]["choices"] = list(reversed(choices))
    return record


def execute(request, now, checkpoint):
    spec = request["spec"]
    task, cases = bind(spec)
    program = lower(task.contract.problem, request["source"])
    if task.id != request["task"] or program.id != request["program"]:
        raise Diagnostic("E_SCOPE", "/worker", "frozen task and program", task.id)
    if "replay" in request:
        plan = request["replay"]
        case = cases[plan["case"]]
        limits = request["limits"]
        trace = execute_path(program, task, case, None, plan["actions"], False, limits["fuel"], limits["limit"])
        checkpoint(dict(task=task.id, program=program.id, instance=case.id, actions=trace["actions"],
                        status=trace["status"], digest=identity("trace", trace)))
        return
    rows = []
    for case, raw in zip(cases, spec["data"]):
        rows.append(_case(task, program, case, raw, request["limits"]))
        checkpoint(dict(task=task.id, program=program.id, cases=rows))


if __name__ == "__main__":
    raise SystemExit(child(execute))
