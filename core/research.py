"""Host-owned analysis requests. References never grant theorem authority."""
from time import perf_counter_ns

from core.math import Diagnostic, fields, identity

REQUESTS = {
    "analyze": (("revision",), ("parent", "certificate", "limits")),
    "concretize": (("revision", "parent", "point"), ("inputs", "limits")),
    "refine": (("revision", "parent", "branch", "row", "weights"), ()),
    "class_lower": (("revision", "inputs"), ("limits",)),
    "check_tightness": (("revision", "upper", "lower", "reference", "algorithm_class"), ("limits",)),
    "derive": (("revision", "target", "unknown"), ("limits",)),
    "synthesize": (("revision", "patches"), ("limits",)),
}
RESUME = "orproof.research-resume.v1"


def lookup(records, ref):
    fields(ref, "/ref", ("index", "id"))
    index = ref["index"]
    if type(index) is not int or not 0 <= index < len(records):
        raise Diagnostic("E_INDEX", "/ref/index", "existing research index", index)
    result = records[index]
    if result["ref"] != ref:
        raise Diagnostic("E_SCOPE", "/ref", result["ref"], ref)
    return result


def _ticket(row):
    return dict(schema=RESUME, workspace=row["scope"]["workspace"], revision=row["scope"]["revision"],
                ref=row["ref"], operation=row["request"]["op"])


def continuation(records, saved, restoring):
    row = lookup(records, saved.get("ref"))
    if saved != _ticket(row) or (not restoring and not row["ticket"]):
        raise Diagnostic("E_EVIDENCE", "/ticket", "interrupted research request", "mismatch")
    if any(other["resumed_from"] == row["ref"] for other in records):
        raise Diagnostic("E_STALE", "/ticket", "unconsumed continuation", row["ref"])
    return row


def summary(row):
    return dict(operation=row["request"]["op"], **{k: row[k] for k in (
        "ref", "scope", "status", "pending", "ticket", "resumed_from")})


def evaluate(adapter, workspace, space, writable, rev, data, records, prior=None):
    if adapter is None:
        raise Diagnostic("E_ANALYSIS", "/op", "configured analysis adapter", data["op"])
    request = prior["request"] if prior else data
    op = request["op"]
    if op not in adapter.limits:
        raise Diagnostic("E_OPERATION", "/op", list(adapter.limits), op)
    limits = dict(adapter.limits[op])
    options = data.get("limits", {})
    if type(options) is not dict:
        raise Diagnostic("E_TYPE", "/limits", "object", options)
    for key, value in options.items():
        if key not in limits or type(value) is not int or not 0 <= value <= limits[key]:
            raise Diagnostic("E_BUDGET", "/limits/"+key, limits.get(key), value)
        limits[key] = value
    request = dict(request, limits=limits)
    task = space.task
    scope = dict(workspace=workspace, revision=rev.id, program=rev.program.id, task=task.id,
                 contract=task.contract.id, reference=task.reference_id, computation=task.computation.id,
                 algorithm_class=task.algorithm_class.id, actions=task.contract.actions)
    dependencies = {}
    for key, allowed in (("parent", ("analyze", "refine")), ("upper", ("analyze",)),
                         ("lower", ("class_lower",))):
        if key not in request:
            continue
        other = lookup(records, request[key])
        if other["scope"] != scope or other["request"]["op"] not in allowed:
            raise Diagnostic("E_SCOPE", "/"+key, dict(scope=scope, operations=allowed), summary(other))
        dependencies[key] = other
    for key in ("reference", "algorithm_class"):
        if key in request and request[key] != scope[key]:
            raise Diagnostic("E_SCOPE", "/"+key, scope[key], request[key])
    start = perf_counter_ns()
    result = adapter.perform(space, writable, rev, request, dependencies)
    elapsed = perf_counter_ns()-start
    # Request identity survives a changed backend verdict. Dependent operations
    # always use the reconstructed results of the current host.
    index = len(records)
    ref = dict(index=index, id=identity("research-request.v1", [scope, index, request]))
    row = dict(schema="orproof.research.v1", ref=ref, scope=scope, request=request,
               elapsed_ns=elapsed, resumed_from=prior["ref"] if prior else None,
               implementation_refinement="open", **result)
    row["ticket"] = _ticket(row) if row["interrupted"] else None
    return row
