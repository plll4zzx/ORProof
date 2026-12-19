"""B01 joint search. Bind every step to the host, including failed abstractions."""
from dataclasses import replace
from itertools import combinations
from pathlib import Path
from types import SimpleNamespace

from core.analysis.projection import UNSAVED, project
from core.knowledge import Catalog
from core.math import Diagnostic, canonical, identity, load, scalar
from core.program import lower
from core.program.implementation import interpreter
from core.synthesis.methods import FRESH, combine
from core.synthesis.queue import screen
from formal.projection import verify as verify_envelope
from frontends.analysis import inputs
from frontends.program_text import parse
from . import performance
from .schedule_flow import schedule_flow
from .schedule_model import threshold
from .schedule_search import parameter_patch, schedule_space
from .threshold import derive, premises

SCHEMA = "orproof.b01-investigation.v1"
EX = Path(__file__).resolve().parents[1] / "examples"
METHODS = Path(__file__).with_name("methods.json")
LIMITS = dict(paths=1000, fuel=100000, limit=100000)


def host(contract=EX/"analysis/b01.json", analysis=EX/"analysis/offline.json"):
    return inputs(EX/"two_machines.json", contract, analysis, [])[0]


def _same(expected, actual, path, code="E_EVIDENCE"):
    if identity(SCHEMA, expected) != identity(SCHEMA, actual):
        raise Diagnostic(code, path, "host reconstruction", "mismatch")


def _read(prior, *keys, default=UNSAVED):
    if prior is UNSAVED:
        return default
    for key in keys:
        if type(prior) is not dict or key not in prior:
            raise Diagnostic("E_MISSING", "/events/"+"/".join(keys), "recorded evidence", key)
        prior = prior[key]
    return prior


def _abstract(full, omitted):
    rows = {k: tuple(r for r in branch if not (k in omitted and r.name == "carried"))
            for k, branch in full.branches.items()}
    return replace(full, branches=rows,
                   scope=dict(full.scope, parent=full.id, omitted=sorted(omitted)))


def _restore(result, omitted):
    """Strengthen one active worst branch, using only the host's original row."""
    def rat(x):
        return scalar("Rat", x, "/result")

    t = rat(result["parameter"])
    for name in sorted(omitted):
        line = result["selected"][name]
        if rat(line["slope"])*t + rat(line["intercept"]) == rat(result["minimum"]):
            return name
    return None


def _methods(task, revision, cert, catalog, prior):
    model = performance.analysis_model(revision.program, task)
    runs = {}
    for branch in model.branches:
        item = cert["bounds"][branch.name]
        support = [r.name for r in branch.rows if scalar("Rat", item["multipliers"][r.name], "/weight")]
        run = combine(catalog, task.id, revision.id, model.id, branch, support,
                      replay=_read(prior, "runs", branch.name, "proposal", default=FRESH))
        if run["outcome"] == "proposed":
            # Check independently on the concrete program, including constants and origins.
            checked = branch.check(model.id, run["proposal"])
            original = branch.check(model.id, item)
            if (checked["weights"], checked["scale"]) != (original["weights"], original["scale"]):
                raise Diagnostic("E_COMBINATION", "/methods", "projected weights", branch.name)
            run["checked"] = checked
        runs[branch.name] = run
    return runs


def _controls(space, scan, instance):
    raw = parse((EX/"program/move_first.orp").read_text(encoding="utf8"))[0]
    manual = lower(space.task.contract.problem, raw)
    fixed = parameter_patch(space, scan, canonical(threshold(schedule_flow(manual))))
    return [dict(origin=origin, program=v.program.id, source=source,
                 trial=screen(space, v, [instance], LIMITS))
            for origin, v, source in (("manual", SimpleNamespace(program=manual), raw),
                                      ("fixed_template", fixed, fixed.source))]


def _edits(space, patch, instance):
    """Try smaller edits first. The four host slots bound the search to 15 subsets."""
    # Validate the full submission before trying any subset. Never silently remove
    # a forbidden, duplicate or stale edit to make a submission acceptable.
    complete = space.apply(space.seed, patch)
    edits = patch["edits"]
    attempts = []
    for size in range(1, len(edits)+1):
        for subset in combinations(edits, size):
            proposal = dict(patch, edits=list(subset))
            try:
                revision = complete if size == len(edits) else space.apply(space.seed, proposal)
            except Diagnostic as exc:
                attempts.append(dict(patch=proposal, status="invalid", diagnostic=exc.record()))
                continue
            trial = screen(space, revision, [instance], LIMITS)
            attempt = dict(revision=revision.record(), trial=trial)
            try:
                problem = premises(revision.program, space.task)
            except Diagnostic as exc:
                attempts.append(dict(attempt, status="unsupported", diagnostic=exc.record()))
                continue
            # A failing literal does not refute the editable structure.
            attempts.append(dict(attempt, status="parameterizable", problem=problem.id))
            return revision, problem, attempts
    return None, None, attempts


def investigate(task, patch, *, refine=True, retrieve=True, budget=8, saved=UNSAVED):
    """Replay with the same inputs, switches and step budget. Never import an old verdict."""
    expected = host()
    if task.id != expected.id:
        raise Diagnostic("E_SCOPE", "/task", expected.describe(), task.describe())
    if type(budget) is not int or budget < 0:
        raise Diagnostic("E_BUDGET", "/budget", "nonnegative integer", budget)
    if type(refine) is not bool or type(retrieve) is not bool:
        raise Diagnostic("E_TYPE", "/switches", "booleans", [refine, retrieve])
    seed = load(EX/"program/greedy.json")
    space = schedule_space(task, seed)
    bad, floor = [load(EX/"analysis"/name) for name in ("bad_order.json", "three_equal.json")]
    instance = task.contract.problem.bind(bad)
    methods = load(METHODS)
    scope = dict(task=task.describe(), seed=seed, space=space.inspect(), patch=patch,
                 interpreter=interpreter()["id"], inputs=dict(screen=bad, lower=floor),
                 methods=methods, refine=refine, retrieve=retrieve, budget=budget, limits=dict(LIMITS))
    old = _read(saved, "events")
    if saved is not UNSAVED:
        _same(scope, _read(saved, "scope"), "/scope", "E_SCOPE")
        if type(old) is not list:
            raise Diagnostic("E_TYPE", "/events", "list", "malformed")
    events = []

    def prior():
        if old is UNSAVED:
            return UNSAVED
        if len(events) >= len(old) or type(old[len(events)]) is not dict:
            raise Diagnostic("E_MISSING", "/events", "next step", len(events))
        return old[len(events)]

    def record(kind, **kwargs):
        event = dict(kind=kind, **kwargs)
        if saved is not UNSAVED:
            _same(event, prior(), "/events/"+str(len(events)))
        events.append(event)

    def finish(pending, reason, selected=None):
        result = dict(schema=SCHEMA, scope=scope, events=events, spent=len(events),
                      status="kernel_tight_checked" if selected else "open", pending=pending,
                      reason=reason, selected=selected, novelty="unassessed",
                      implementation_refinement="open")
        if saved is not UNSAVED:
            _same(result, saved, "/")
        return result

    def trial(revision):
        previous = _read(prior(), "trial", default=None)
        if saved is not UNSAVED and type(previous) is not dict:
            raise Diagnostic("E_TYPE", "/trial", "execution record", "malformed")
        return screen(space, revision, [instance], LIMITS, previous)

    if not budget:
        return finish(["seed"], "budget")
    first = trial(space.seed)
    record("seed", revision=space.seed.record(), trial=first, origin="input_order")
    if first["status"] != "refuted":
        return finish(["seed_counterexample"], "unconfirmed")
    if len(events) == budget:
        return finish(["edit"], "budget")
    scan, full, attempts = _edits(space, patch, instance)
    if scan is None:
        record("edit", attempts=attempts, origin="supplied_edits", change="program")
        return finish(["edit"], "unsupported_structure")
    record("edit", revision=scan.record(), source=scan.source, trial=attempts[-1]["trial"],
           attempts=attempts, origin="supplied_edits", change="program")
    omitted = {k: row for k, rows in full.branches.items() for row in rows if row.name == "carried"}
    while omitted:
        if len(events) == budget:
            return finish(["project"], "budget")
        q = _abstract(full, omitted)
        projection = project(q, saved=_read(prior(), "projection"), limit=LIMITS["limit"])
        result = projection["result"]
        key = _restore(result, omitted)
        restore = dict(branch=key, row=omitted[key].record()) if key and refine else None
        record("project", revision=scan.id, projection=projection, restore=restore,
               change="abstraction", class_lower=None)
        if restore is None:
            return finish(["refine"], "disabled" if not refine else "no_active_row")
        del omitted[key]

    if len(events) == budget:
        return finish(["derive"], "budget")
    candidate, cert = derive(scan.program, task, _read(prior(), "derivation"), limit=LIMITS["limit"])
    record("derive", revision=scan.id, derivation=cert, change="abstraction", class_lower=None)
    if candidate is None:
        return finish(["edit"], "insufficient_envelope")
    if len(events) == budget:
        return finish(["specialize"], "budget")
    projection = cert["projection"]
    value = projection["result"]["parameter"]
    child = scan if candidate.id == scan.program.id else parameter_patch(space, scan, value)
    if child.program.id != candidate.id:
        raise Diagnostic("E_SUBJECT", "/specialize", candidate.id, child.program.id)
    tested = trial(child)
    record("specialize", revision=child.record(), source=child.source, trial=tested,
           origin="exact_projection", change="program" if child is not scan else "proof",
           controls=_controls(space, scan, instance))
    if tested["status"] != "screened":
        return finish(["edit"], tested["status"])
    if len(events) == budget:
        return finish(["combine"], "budget")
    # The projection already provides an independently checkable fallback.
    # Turning retrieval off must not suppress it or manufacture a failed proof.
    runs = _methods(task, child, cert["bounds"], Catalog(methods), prior()) if retrieve else {}
    record("combine", runs=runs, origin="combine_rows@1" if retrieve else "projection_only")
    if len(events) == budget:
        return finish(["kernel"], "budget")
    envelope = verify_envelope(projection)
    proof = performance.verify(candidate, task, task.contract.problem.bind(floor),
                               _read(prior(), "proof", "certificate", default=performance.UNSAVED),
                               linear=cert["bounds"], limit=LIMITS["limit"])
    record("kernel", revision=child.id, envelope=envelope, proof=proof, origin="lean")
    pending = []
    if envelope["status"] != "kernel_envelope_checked":
        pending.append("envelope")
    if proof["status"] != "kernel_tight_checked":
        pending.append("tightness")
    return finish(pending, "incomplete" if pending else "matched_class_bounds",
                  None if pending else child.id)
