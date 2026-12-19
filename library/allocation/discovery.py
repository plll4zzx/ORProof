"""Retrieve candidate reformulations, replay flow certificates, then prove the host claim."""
from pathlib import Path
from time import perf_counter_ns
import tracemalloc

from core.knowledge import Catalog
from core.math import Diagnostic, identity, load
from core.synthesis.research import Pending, Proposal, Research, replay
from formal.allocation import verify
from .model import enumerate_allocations
from .rewrite import construct
from .structure import Opening, analyze, source

LIBRARY = Path(__file__).resolve().parents[1] / "catalog.json"
GOALS = {"decision": ("exact", "relaxation"), "lower": ("relaxation", "exact"),
         "upper": ("restriction", "exact", "relaxation")}


def _matches(catalog, facts, task, goal):
    forward = catalog.search(facts)
    for priority, relation in enumerate(GOALS[goal], 1):
        query = ["reformulate", task, "minimize", relation]
        for row in catalog.search(facts, query):
            if row["status"] == "proposal_only" and row in forward and row["kind"] == "method":
                yield priority, row


def _measure(metrics, name, phase, fn):
    if metrics is None:
        return fn()
    start = perf_counter_ns()
    own = not tracemalloc.is_tracing()
    if own:
        tracemalloc.start()
    try:
        return fn()
    finally:
        peak = tracemalloc.get_traced_memory()[1] if own else None
        if own:
            tracemalloc.stop()
        metrics.setdefault(name, {})[phase] = dict(ns=perf_counter_ns()-start, peak_python_bytes=peak)


def _close(root, goal, result):
    if result["original_status"] == "infeasible" and goal != "upper":
        proof = verify(root)
    elif goal == "upper" and result["answer"] is not None:
        proof = verify(root, answer=result["answer"])
    elif goal == "lower" and result["lower"] is not None:
        proof = verify(root, result["lower"])
    elif goal == "decision" and result["original_status"] == "optimal":
        proof = verify(root, result["lower"], result["answer"])
    else:
        raise Diagnostic("E_TRANSFER", "/original", goal, result["original_status"])
    if proof["status"] != "accepted":
        return Pending(proof)
    return dict(guarantee=goal, kernel=proof, lower=None if goal == "upper" else result["lower"],
                answer=None if goal == "lower" else result["answer"],
                upper=None if goal == "lower" else result["upper"],
                infeasible=result["original_status"] == "infeasible")


def discover(s, *, root=None, opening=None, restrict=None, goal="decision", withdraw=(), budget=64,
             saved=None, metrics=None):
    """The validated snapshot and fee schedule belong to the host, not the archive."""
    if goal not in GOALS:
        raise Diagnostic("E_GOAL", "/goal", list(GOALS), goal)
    fee = Opening.read(s, opening) if opening is not None else None
    if root is None:
        root = source(s, fee)
    structure = _measure(metrics, "shared", "analysis", lambda: analyze(s, root, fee))
    facts = list(structure["facts"])
    column = None
    if restrict is not None:
        if restrict not in s.buckets:
            raise Diagnostic("E_LABEL", "/restrict", s.buckets, restrict)
        column = s.buckets.index(restrict)
        facts.append(["restrict_bucket", root.id, column])
    catalog = Catalog(load(LIBRARY), withdraw)
    task = dict(snapshot=s.id, root=root.id, goal=goal, direction="minimize",
                objectives=structure["objectives"], authorization=s.authorization)
    graph = Research(task)
    scope = dict(snapshot=s.id, root=root.id)
    graph.goal("original", goal, environment=scope, assumptions=[], scope="instance", allow=["provide_proof"])
    models = {}
    certificates = {}
    if saved is not None:
        if (type(saved) is not dict or type(saved.get("certificates")) is not dict
                or saved.get("scope") != scope):
            raise Diagnostic("E_SCOPE", "/archive", scope, "invalid or obsolete archive")

    def build(edit, deps):
        name = edit["method"]
        model = _measure(metrics, name, "model", lambda: construct(s, root, fee, name, column))
        if model.form.relation != edit["match"]["conclusion"][3]:
            raise Diagnostic("E_RELATION", "/match", model.form.relation, edit["match"]["conclusion"])
        models[name] = model
        return model.trace()

    def check(edit, deps):
        name = edit["method"]
        model = models[name]
        if model.form.id != deps[name + ".model"]["id"]:
            raise Diagnostic("E_SCOPE", "/model", model.form.id, "mismatch")
        if saved is None:
            proposal = _measure(metrics, name, "solve", lambda: model.propose(catalog))
        else:
            if name not in saved["certificates"]:
                raise Diagnostic("E_REPLAY", "/certificates", name, "missing")
            proposal = saved["certificates"][name]
        checked = _measure(metrics, name, "verify", lambda: model.replay(catalog, proposal))
        certificates[name] = proposal
        return checked

    def finish(edit, deps):
        name = edit["method"]
        return _measure(metrics, name, "kernel", lambda: _close(root, goal, deps[name + ".flow"]))

    for priority, match in _matches(catalog, facts, root.id, goal):
        name = match["entry"].split("@")[0]
        env = dict(method=name, revision=match["revision"])
        for suffix, kind in ((".model", "change_model"), (".flow", "provide_proof")):
            graph.goal(name+suffix, suffix[1:], environment=env, assumptions=[], scope="instance", allow=[kind])
        origin = "agent" if name == "restrict_routes" else "library"
        graph.register(Proposal(name+".model", name+".model", "change_model", dict(method=name, match=match),
                                (), "checked_reformulation", origin, 1, build))
        graph.register(Proposal(name+".flow", name+".flow", "provide_proof", dict(method=name),
                                (name+".model",), "integral_residual_or_cut", "host", 1, check))
        graph.register(Proposal(name, "original", "provide_proof", dict(method=name),
                                (name+".flow",), "lean_original", "host", priority, finish))

    run = graph.run("original", budget)
    accepted = {path: run["nodes"][path]["evidence"] for path in run["goals"]["original"]["alternatives"]
                if run["nodes"][path]["status"] == "proved"}
    best = run["goals"]["original"]["selected"]
    if accepted and goal == "upper":
        best = min(accepted, key=lambda name: accepted[name]["upper"])
    if accepted and goal == "lower":
        best = max(accepted, key=lambda name: (accepted[name]["infeasible"], accepted[name]["lower"]))
    archive = dict(schema="orproof.allocation-search.v1", scope=scope, structure=structure, facts=facts,
                   matches=catalog.search(facts), withdrawn=sorted(catalog.withdrawn), search=run,
                   certificates=certificates, best=best, release="withheld")
    if saved is not None:
        replay(saved, archive)
    return archive


def compare(s, *, root=None, opening=None, limit=100000, **options):
    """Measure independently of evidence. Enumeration is an optional differential check."""
    if type(limit) is not int or limit < 0:
        raise Diagnostic("E_BUDGET", "/limit", "nonnegative candidate count", limit)
    metrics = {}
    if root is None:
        fee = Opening.read(s, opening) if opening is not None else None
        root = _measure(metrics, "shared", "source", lambda: source(s, fee))
    archive = discover(s, root=root, opening=opening, metrics=metrics, **options)
    direct = _measure(metrics, "direct", "enumerate", lambda: enumerate_allocations(root, limit))
    for name in archive["certificates"]:
        result = archive["search"]["nodes"]["apply/"+name+".flow"]["evidence"]
        if direct["status"] == "unknown":
            continue
        score = direct["score"]
        lower, upper = result["lower"], result["upper"]
        if ((score is None and upper is not None) or
                (score is not None and (result["original_status"] == "infeasible"
                 or lower is not None and lower > score or upper is not None and upper < score))):
            raise Diagnostic("E_DISAGREEMENT", "/comparison/" + name, score, [lower, upper])
    return archive, dict(metrics=metrics, direct=direct, root=root.id, digest=identity("archive", archive))
