"""Expose B01 research operations without making the workspace depend on scheduling."""
from pathlib import Path

from core.analysis.linear import Row
from core.backends import isolated
from core.backends.portfolio import Budget
from core.math import Diagnostic, canonical, fields, scalar
from formal.kernel import digest
from formal.projection import verify as verify_envelope
from frontends.bounds import verify as verify_bound
from library import performance
from library.schedule_search import parameter_patch
from library.threshold import derive


def _result(status, pending=(), *, interrupted=False, **values):
    return dict(status=status, pending=list(pending), interrupted=interrupted, **values)


def _model(program, task, parent):
    model = performance.analysis_model(program, task)
    if parent:
        for witness in parent["refinements"]:
            model = model.extend(witness)
        if model.id != parent["model"]:
            raise Diagnostic("E_SCOPE", "/parent/model", model.id, parent["model"])
    return model


def _description(model):
    return dict(model=model.id, abstraction=model.record(), refinements=list(model.refinements))


def _analyze(space, rev, request, deps):
    task = space.task
    model = _model(rev.program, task, deps.get("parent"))
    desc = _description(model)
    if "certificate" in request:
        cert = request["certificate"]
        model.check(cert)
    else:
        cert = model.propose()
        try:
            model.check(cert)
        except Diagnostic as exc:
            if exc.code != "E_COMBINATION":
                raise
            # A failed combination says nothing about the existence of a real bad run.
            return _result("open", ["branch_bounds", "coverage", "domination", "transfer"],
                           diagnostic=exc.record(), program_upper=None, **desc)
    if not request["limits"]["modules"]:
        return _result("incomplete", ["coverage", "domination", "zero_reference", "transfer"],
                       interrupted=True, certificate=cert, program_upper=None, **desc)
    report = verify_bound(rev.program, task, cert)
    pending = [key for key in ("coverage", "domination", "zero_reference", "transfer")
               if report[key] != "proved"]
    return _result(report["status"], pending, interrupted=report["kernel"]["status"] == "unknown",
                   certificate=cert, program_upper=report["program_upper"], proof=report, **desc)


def _refine(space, rev, request, deps):
    parent = _model(rev.program, space.task, deps["parent"])
    if len(parent.refinements) >= 64:
        raise Diagnostic("E_BUDGET", "/refinements", 64, len(parent.refinements)+1)
    spec = request["row"]
    fields(spec, "/row", ("name", "terms", "constant", "origin"))
    if (type(spec["name"]) is not str or not spec["name"].isidentifier()
            or type(spec["terms"]) is not dict or type(spec["origin"]) is not dict):
        raise Diagnostic("E_ROW", "/row", "named affine row with source", spec)
    weights = request["weights"]
    if type(weights) is not dict:
        raise Diagnostic("E_TYPE", "/weights", "nonnegative multipliers", weights)
    for name, value in weights.items():
        scalar("Rat", value, "/weights/"+name)
    model = parent.refine(request["branch"], Row.make(**spec), weights)
    return _result("linear_consequence_checked", ["branch_bounds", "coverage", "domination", "transfer"],
                   parent=parent.id, affected=[request["branch"]], program_upper=None, **_description(model))


def _derive(space, rev, request, deps):
    task = space.task
    if (type(request["target"]) is not int or request["target"] != task.target
            or request["unknown"] != "t"):
        raise Diagnostic("E_SCOPE", "/derive", [task.target, "t"], [request["target"], request["unknown"]])
    limits = request["limits"]
    try:
        candidate, cert = derive(rev.program, task, limit=limits["limit"])
    except Diagnostic as exc:
        if exc.code != "E_BUDGET":
            raise
        return _result("incomplete", ["project", "envelope"], interrupted=True, diagnostic=exc.record())
    projection = cert["projection"]
    result = dict(certificate=cert, parameter=projection["result"]["parameter"], patch=None,
                  direction="sufficient", program_theorem="open")
    if candidate and candidate.id != rev.program.id:
        result["patch"] = parameter_patch(space, rev, result["parameter"]).patch
    if not limits["modules"]:
        return _result("incomplete", ["envelope"], interrupted=True, **result)
    envelope = verify_envelope(projection)
    checked = envelope["status"] == "kernel_envelope_checked"
    return _result(envelope["status"], [] if checked else ["envelope"], envelope=envelope,
                   interrupted=envelope["status"] == "unknown", **result)


def _tightness(space, rev, request, deps):
    upper, lower = deps["upper"], deps["lower"]
    task = space.task
    limits = request["limits"]
    cert = lower.get("evidence", {}).get("certificate")
    if not cert or upper["status"] != "kernel_transfer_checked":
        return _result("open", (["upper"] if not upper["program_upper"] else []) + ([] if cert else ["lower"]),
                       tightness="open", gap=None, attainment=dict(status="open"))
    instance = task.contract.problem.bind(lower["request"]["inputs"])
    linear = upper["certificate"]
    model = _model(rev.program, task, upper)
    model.check(linear)
    graph = upper["proof"]["kernel"]["graph"]
    if graph["scope"]["analysis_model"] != model.id:
        raise Diagnostic("E_SCOPE", "/upper", model.id, graph["scope"]["analysis_model"])
    if limits["modules"] < 3 or limits["limit"] < cert["comparison"]["checked"]:
        return _result("incomplete", ["upper_replay", "kernel_lower", "composition", "attainment"],
                       interrupted=True, tightness="open", gap=None, attainment=dict(status="open"))
    saved = dict(schema=performance.SCHEMA, upper=graph, lower=cert,
                 composition=performance._composition(task, instance, graph, cert))
    proof = performance.verify(rev.program, task, instance, saved, linear=linear, limit=limits["limit"])
    pending = []
    if proof["program_upper"] is None:
        pending.append("upper_replay")
    if proof["class_lower"] is None:
        pending.append("kernel_lower")
    gap = None
    if proof["combination"]["status"] != "proved":
        pending.append("composition")
    else:
        difference = (scalar("Rat", proof["program_upper"], "/program_upper")
                      - scalar("Rat", proof["class_lower"], "/class_lower"))
        gap = canonical(difference)
        if difference > 0:
            pending.append("close_gap")
    if proof["tightness"] != "proved":
        pending.append("attainment")
    interrupted = (proof["lower_proof"]["status"] == "unknown"
                   or proof["upper_proof"]["status"] == "unknown"
                   or proof["combination"]["status"] == "unknown")
    return _result(proof["status"], pending, interrupted=interrupted, tightness=proof["tightness"],
                   program_upper=proof["program_upper"], class_lower=proof["class_lower"],
                   attainment=proof["worst_case"], gap=gap, proof=proof)


class ScheduleResearch:
    operations = dict(analyze=_analyze, refine=_refine, derive=_derive, check_tightness=_tightness)

    def __init__(self, review):
        self.spec = review.spec
        limit = review.limits["limit"]
        isolated_limits = {k: review.limits[k] for k in ("wall_ms", "memory_bytes", "limit")}
        search = dict(isolated_limits, paths=review.limits["paths"], fuel=review.limits["fuel"])
        self.limits = dict(analyze=dict(modules=1), refine={}, derive=dict(limit=limit, modules=1),
                           concretize=search, synthesize=dict(search, candidates=32),
                           class_lower=isolated_limits, check_tightness=dict(limit=limit, modules=3))

    def manifest(self):
        root = Path(__file__).resolve().parents[1]
        paths = ("frontends/schedule_research.py", "frontends/bounds.py", "core/research.py",
                 "frontends/research_worker.py", "core/analysis/projection.py", "core/synthesis/queue.py",
                 "library/schedule_search.py", "library/schedule_flow.py", "core/analysis/flow.py",
                 "library/performance.py", "library/concretize.py", "library/schedule_model.py",
                 "library/threshold.py", "core/analysis/linear.py", "core/analysis/evidence.py",
                 "library/ratio_bridge.py", "formal/analysis.py", "formal/linear.py", "formal/projection.py")
        return dict(rule=performance.RULE, unknowns=["t"], limits=self.limits,
                    sources={p: digest((root/p).read_text(encoding="utf8")) for p in paths})

    def perform(self, space, writable, rev, request, dependencies):
        op = request["op"]
        if op in self.operations:
            result = self.operations[op](space, rev, request, dependencies)
            if result.get("patch") and "preprocess" not in writable:
                result.update(patch=None, blocked="E_PERMISSION")
            return result
        limits = request["limits"]
        budget = Budget(limits["wall_ms"], 0, limits["memory_bytes"])
        if op == "synthesize" and rev.id != space.seed.id:
            raise Diagnostic("E_SCOPE", "/revision", space.seed.id, rev.id)
        deps = {k: {f: v[f] for f in ("model", "refinements")} for k, v in dependencies.items()}
        args = dict(spec=self.spec, task=space.task.id, program=rev.program.id, source=rev.source,
                    space=space.id, writable=sorted(writable), request=request, dependencies=deps)
        run = isolated.run("frontends.research_worker", args, budget)
        resources = {k: run[k] for k in ("elapsed_ns", "peak_worker_bytes", "interruption")}
        if run["interruption"]:
            return _result("unknown", [op], interrupted=True, resources=resources)
        if "error" in run["state"]:
            raise Diagnostic(**run["state"]["error"])
        return dict(run["state"]["result"], resources=resources)
