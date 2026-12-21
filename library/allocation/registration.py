"""Bind the complete scale schedule to an environment and retain every adverse pair."""
from collections import Counter
from copy import deepcopy
import re

from core.math import fields, identity
from core.wire import FRAME, REPORT, limit
from library.allocation import replication, study
from library.allocation.replication import require

SCHEMA = "orproof.scale-registration.v1"
REVIEW = "orproof.scale-review.v1"


def schedule(plan):
    """Bound the Cartesian expansion before constructing input matrices or schedules."""
    FRAME.encode(plan, "/plan")
    fields(plan, "/plan", ("schema", "generator", "seeds", "repeats", "modes", "order", "tiers",
                           "quality", "budget", "enumeration_cap"))
    require(type(plan["tiers"]) is list and type(plan["seeds"]) is list and
            type(plan["repeats"]) is int and plan["repeats"] >= 2, "/plan", "finite schedule", "invalid")
    count = len(plan["seeds"])*plan["repeats"]*len(study.MODES)
    limit("/plan", "trials", FRAME.nodes, count*len(plan["tiers"]))
    cells = 0
    for tier in plan["tiers"]:
        fields(tier, "/tiers", ("orders", "buckets", "eligible"))
        require(all(type(tier[k]) is int and tier[k] > 0 for k in tier), "/tiers", "positive sizes", "invalid")
        cells += tier["orders"]*tier["buckets"]
    limit("/plan", "scheduled_cells", REPORT.nodes, cells*count)
    manifest, _ = replication.prepare(plan)
    return manifest


def _registration(manifest, env):
    fields(env, "/environment", ("python", "machine", "cpu", "os", "logical_cpus", "threads",
                                 "implementation", "arithmetic", "memory"))
    require(all(type(env[k]) is str and env[k].strip() for k in ("python", "machine", "cpu", "os", "implementation"))
            and re.fullmatch("[0-9a-f]{64}", env["implementation"])
            and type(env["logical_cpus"]) is int and env["logical_cpus"] > 0
            and type(env["threads"]) is int and env["threads"] == manifest["threads"] == 1
            and env["arithmetic"] == "integer"
            and env["memory"] in ("job_private_commit", "address_space_limit_peak_rss"),
            "/environment", "fixed implementation, hardware and thread policy", "invalid")
    plan = manifest["plan"]
    n = len(manifest["schedule"])
    record = dict(schema=SCHEMA, plan=deepcopy(plan), schedule=manifest["id"], environment=deepcopy(env),
                  trials=n, serial_wall_ms=n*plan["budget"]["wall_ms"],
                  admission=list(replication.SUCCESS), metric="lexicographic_cost_moved",
                  missing="retain_in_denominator", pairing=["tier","input","repeat"])
    return dict(record, id=identity(SCHEMA, record))


def register(plan):
    return _registration(schedule(plan), study.environment())


def _validate(registration, pin):
    require(type(registration) is dict and "plan" in registration and "environment" in registration,
            "/registration", "complete registration", "missing")
    manifest = schedule(registration["plan"])
    expected = _registration(manifest, registration["environment"])
    require(expected["id"] == pin and identity(SCHEMA, registration) == identity(SCHEMA, expected),
            "/registration", "external registration identity", "different")
    return manifest


def run(registration, pin):
    manifest = _validate(registration, pin)
    return replication.repeated(manifest["plan"], expected=manifest["id"], registration=registration)


def contrasts(manifest, rows):
    """Recalculate paired counts and the largest loss from individual, ordered trials."""
    groups = {}
    for slot, row in zip(manifest["schedule"], rows):
        require(all(slot[k] == row[k] for k in slot), "/slot", "registered position", "different")
        pair = slot["tier"], slot["input"], slot["repeat"]
        group = groups.setdefault(pair, {})
        require(slot["mode"] not in group, "/slot", "distinct arm", "duplicate")
        group[slot["mode"]] = row
    require(len(rows) == len(manifest["schedule"]) and all(set(g) == set(study.MODES) for g in groups.values()),
            "/slot", "complete pairs", "incomplete")
    results = {}
    for a, b in [("direct", "flow"), ("direct", "cooperative"), ("flow", "cooperative"),
                *(("cooperative", m) for m in manifest["plan"]["modes"][3:])]:
        counts = Counter()
        lost, worst, slowest = [], None, None
        for group in groups.values():
            left, right = group[a], group[b]
            ids = dict(tier=left["tier"], seed=left["seed"], repeat=left["repeat"],
                       left=left["tag"], right=right["tag"])
            if not left["admitted"] or not right["admitted"]:
                if left["admitted"]:
                    lost.append(dict(ids, outcome=right["outcome"]))
                counts["lost" if left["admitted"] else "gained" if right["admitted"] else "neither"] += 1
                continue
            delta = [y-x for x, y in zip(left["score"], right["score"])]
            counts["worse" if delta > [0, 0] else "better" if delta < [0, 0] else "tie"] += 1
            if delta > [0, 0] and (worst is None or delta > worst["delta"]):
                worst = dict(ids, delta=delta)
            time = right["elapsed_ns"]-left["elapsed_ns"]
            if time > 0 and (slowest is None or time > slowest["elapsed_delta_ns"]):
                slowest = dict(ids, elapsed_delta_ns=time)
        totals = {k: counts[k] for k in ("lost", "gained", "neither", "better", "worse", "tie")}
        results[a+" -> "+b] = dict(n=len(groups), counts=totals, lost=lost,
                                     worst_regression=worst, largest_delay=slowest)
    return results


def review(archive, digest, *, registration=None, pin=None, plan=None, schedule_id=None):
    """Replay supplied evidence only. A historical schedule cannot establish preregistration."""
    require(type(archive) is dict and archive.get("digest") == digest ==
            identity("allocation.repetitions", {k:v for k, v in archive.items() if k != "digest"}),
            "/archive", "externally retained observation identity", "different")
    if registration is not None:
        require(plan is None and schedule_id is None, "/registration", "single mode", "conflict")
        manifest = _validate(registration, pin)
    else:
        require(pin is None and plan is not None, "/registration", "historical plan", "missing")
        manifest = schedule(plan)
        require(manifest["id"] == schedule_id, "/schedule", "historical schedule", "different")
        _registration(manifest, archive["environment"])
    require(archive.get("registration") == pin, "/archive", "matching registration", "different")
    checked = replication.repeated(manifest["plan"], saved=archive, expected=manifest["id"], registration=registration)
    rows = checked["rows"]
    summary = checked["summary"]
    pairs = contrasts(manifest, rows)
    for key, pair in pairs.items():
        expected = [tier["contrasts"][key] for tier in summary["tiers"]]
        require(all(pair["counts"][k] == sum(item[k] for item in expected)
                    for k in ("gained", "lost", "neither", "better", "worse", "tie")),
                "/contrasts", "matching tier totals", "different")
    result = dict(schema=REVIEW, status="rechecked", registration=pin, schedule=manifest["id"], archive=digest,
                  environment="registered" if registration is not None else "historical_only",
                  environment_id=identity("environment", checked["environment"]),
                  outcomes=dict(Counter(row["outcome"] for row in rows)), trials=len(rows),
                  admitted=summary["admitted"], calibrated=summary["calibrated"], contrasts=pairs,
                  independent_custody="open", measurement_authenticity="open", acceptance="open")
    return dict(result, id=identity(REVIEW, result))
