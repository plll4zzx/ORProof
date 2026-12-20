"""Run a predeclared, paired allocation study and replay the mathematical evidence."""
from copy import deepcopy
import hashlib
import os
from pathlib import Path
import platform
import sys

from core.backends.isolated import run
from core.math import Diagnostic, fields, identity, load, scalar
from .portfolio import MODES, restore, validate

ROOT = Path(__file__).resolve().parents[2]
TEMPLATE = ROOT / "examples/production/task.json"
PLAN = ROOT / "examples/portfolio/study.json"


def environment():
    files = [*sorted((ROOT / "core").rglob("*.py")), *sorted((ROOT / "library").rglob("*.py")),
             ROOT/"library/catalog.json"]
    sources = {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
    return dict(python=sys.version, machine=platform.machine(), cpu=platform.processor(),
                os=platform.platform(), logical_cpus=os.cpu_count(), threads=1,
                implementation=identity("allocation.sources", sources), arithmetic="integer",
                memory="job_private_commit" if os.name == "nt" else "address_space_limit_peak_rss")


def generate(template, tier, seed):
    """One unit per order. Seeded prefix lengths realize exactly the given number of arcs."""
    fields(tier, "/tier", ("orders", "buckets", "eligible"))
    m, n, count = [scalar("Nat", tier[k], "/tier/"+k) for k in ("orders", "buckets", "eligible")]
    if not m or not n or not m <= count <= m*n or m*n > 100000:
        raise Diagnostic("E_SHAPE", "/tier", "positive sizes, feasible density, <=100000 cells", tier)
    def rank(tag, i):
        return identity("deadline-prefix.v1", [seed, tag, i])
    deadlines = [1]*m
    slots = sorted(range(m*(n-1)), key=lambda i: rank("edge", i))
    for cell in slots[:count-m]:
        deadlines[cell % m] += 1
    baseline = [[0]*n for _ in range(m)]
    capacity = [0]*n
    for i, degree in enumerate(deadlines):
        baseline[i][int(rank("old", i), 16) % degree] = 1
        capacity[int(rank("feasible", i), 16) % degree] += 1
    capacity[-1] += max(1, m//4)
    prices = [10 + int(rank("cost", i), 16) % 10 for i in range(n)]
    spec = deepcopy(template)
    spec.update(revision="deadline-prefix.v1", orders=[f"o{i}" for i in range(m)],
                buckets=[f"b{j}" for j in range(n)], demand=[1]*m, deadlines=deadlines,
                shifts=list(range(1, n+1)), purchase_limits=[0]*n, baseline=baseline,
                locked=[[0]*n for _ in range(m)])
    spec["provenance"]["source"] = "deadline-prefix.v1/" + str(seed)
    spec["scenarios"] = {"generated": dict(template["scenarios"]["base"], capacity=capacity, price=prices)}
    return spec


def _summary(worker):
    state = worker["state"]
    if worker["interruption"] not in (None, "memory_limit", "timeout", "cancelled", "worker_error"):
        raise Diagnostic("E_STOP", "/interruption", "resource outcome", worker["interruption"])
    if not worker["interruption"] and (not state or not state["report"]["ledger"]["stop"]):
        raise Diagnostic("E_REPLAY", "/worker", "complete run or interruption", "missing")
    report = state["report"] if state else None
    ledger = report["ledger"] if report else {}
    curve = ledger.get("curve", [])
    first = next((row["at_ns"] for row in curve if row["upper"] is not None), None)
    return dict(stop=ledger.get("stop") or worker["interruption"], interruption=worker["interruption"],
                score=report["score"] if report else None, upper_pair=report["upper_pair"] if report else None,
                lower_pair=report["lower_pair"] if report else None,
                first_feasible_ns=first, elapsed_ns=worker["elapsed_ns"], peak_worker_bytes=worker["peak_worker_bytes"],
                verified=len(curve), upper=ledger.get("upper"), lower=ledger.get("lower"),
                point=ledger.get("point"), providers=ledger.get("providers"), quality=ledger.get("quality"),
                curve=curve, pending=report["pending"] if report else None, release="withheld")


def trial(request, *, cancelled=None, saved=None):
    budget = validate(request)
    task = identity("allocation.trial.v1", request)
    if saved is None:
        worker = run("library.allocation.trial", request, budget, cancelled)
    else:
        fields(saved, "/archive", ("task", "worker", "summary", "digest"))
        if saved["task"] != task:
            raise Diagnostic("E_SCOPE", "/task", task, saved["task"])
        worker = saved["worker"]
        if saved["digest"] != identity("trial.v1", [task, worker]):
            raise Diagnostic("E_REPLAY", "/worker", "unchanged observations", "mismatch")
        if worker["state"]:
            restore(request, worker["state"]["report"])
    summary = _summary(worker)
    if saved is not None and identity("summary", saved["summary"]) != identity("summary", summary):
        raise Diagnostic("E_REPLAY", "/summary", "reconstructed summary", "mismatch")
    return dict(task=task, worker=worker, summary=summary, digest=identity("trial.v1", [task, worker]))


# Only this archived experiment predates the move of production-case.md.
ARCHIVED_STUDY = "dbdb19dde3f385b84925839736b7eb14fedc9b225850dde4d357a487506387dd"
ARCHIVED_TEMPLATE = "c7d222ad7b9dc3d7f24f7bd4ec0ba5ece5fc97659bc731935ddf1d1bfc7c9b67"


def _study_template(saved):
    template = load(TEMPLATE)
    if saved is None or saved["digest"] != ARCHIVED_STUDY:
        return template
    payload = {k:v for k,v in saved.items() if k != "digest"}
    if identity("allocation.study.v1", payload) != ARCHIVED_STUDY:
        raise Diagnostic("E_REPLAY", "/study", "original archived study", "modified observations")
    # Recover exactly the historical source labels before rebuilding trial keys.
    # All other fields, including approvals, are part of the template pin.
    relocated = "69e6d80714461c1141485876d850d86cb6867cff01fdded61c7910b2d88610c4"
    if identity("template", template) not in (ARCHIVED_TEMPLATE, relocated):
        raise Diagnostic("E_SCOPE", "/template", "known source revision", identity("template", template))
    historical = deepcopy(template)
    for row in [*historical["rules"].values(), historical["provenance"]]:
        source = row["source"]
        if source.startswith("docs/legacy/p5/production-case.md#"):
            row["source"] = source.replace("docs/legacy/p5/", "docs/", 1)
    if identity("template", historical) != ARCHIVED_TEMPLATE:
        raise Diagnostic("E_SCOPE", "/template", ARCHIVED_TEMPLATE, identity("template", historical))
    return historical


def study(plan, saved=None):
    fields(plan, "/study", ("schema", "generator", "seed", "tiers", "quality", "budget", "enumeration_cap"))
    if (plan["schema"] != "orproof.allocation-study.v1" or plan["generator"] != "deadline-prefix.v1"
            or type(plan["tiers"]) is not list or len(plan["tiers"]) < 3):
        raise Diagnostic("E_STUDY", "/study", "deadline-prefix.v1 and at least three tiers", "invalid")
    seed = scalar("Nat", plan["seed"], "/seed")
    if saved is not None:
        fields(saved, "/study", ("plan", "environment", "runs", "summary", "digest"))
        if (identity("plan", saved["plan"]) != identity("plan", plan) or type(saved["runs"]) is not list or
                len(saved["runs"]) != len(plan["tiers"])*len(MODES)):
            raise Diagnostic("E_SCOPE", "/study", "same plan and all trials", "mismatch")
    env = environment() if saved is None else saved["environment"]
    template = _study_template(saved)
    runs, scores = [], []
    previous = 0
    for tier in plan["tiers"]:
        data = generate(template, tier, seed)
        cells = len(data["orders"])*len(data["buckets"])
        if cells <= previous:
            raise Diagnostic("E_STUDY", "/tiers", "strictly increasing problem sizes", cells)
        previous = cells
        lo, hi = [], []
        for mode in MODES:
            request = dict(data=data, case="generated", mode=mode, quality=plan["quality"],
                           budget=plan["budget"], enumeration_cap=plan["enumeration_cap"])
            archived = None if saved is None else saved["runs"][len(runs)]
            if saved is not None and type(archived) is not dict:
                raise Diagnostic("E_REPLAY", "/runs", "archived trial", "missing")
            row = trial(request, saved=archived)
            runs.append(row)
            result = row["summary"]
            if result["lower"] is not None:
                lo.append(result["lower"])
            if result["upper"] is not None:
                hi.append(result["upper"])
            scores.append(dict(cells=cells, mode=mode, **{k: result[k] for k in (
                "stop", "interruption", "first_feasible_ns", "elapsed_ns", "peak_worker_bytes", "lower", "upper")}))
        if lo and hi and max(lo) > min(hi):
            raise Diagnostic("E_CONFLICT", "/study", "compatible bounds", [lo, hi])
    calibrated = (scores[0]["stop"] == scores[1]["stop"] == "optimal" and
                  scores[0]["upper"] == scores[1]["upper"])
    summary = dict(trials=len(runs), achieved=sum(r["stop"] in ("optimal", "quality") for r in scores),
                   calibration=calibrated, results=scores)
    result = dict(plan=plan, environment=env, runs=runs, summary=summary)
    result["digest"] = identity("allocation.study.v1", result)
    if saved is not None and identity("report", result) != identity("report", saved):
        raise Diagnostic("E_REPLAY", "/study", "complete host reconstruction", "mismatch")
    return result
