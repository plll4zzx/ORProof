"""Predeclared paired allocation runs. Repeats never increase the count of instances."""
from collections import Counter
from statistics import median_low

from core.math import Diagnostic, fields, identity, load, scalar
from . import study
from .portfolio import MODES, validate

SCHEMA = "orproof.allocation-study.v2"
MEASUREMENTS = ("first_feasible_ns", "elapsed_ns", "peak_worker_bytes", "conversion_ns", "model_ns",
                "build_ns", "solve_ns", "recheck_ns", "recovery_and_verify_ns", "startup_and_transfer_ns")
SUCCESS = ("optimal", "quality")


def require(test, path, expected, got):
    if not test:
        raise Diagnostic("E_STUDY", path, expected, got)


def _request(plan, data, mode, tag):
    return dict(data=data, case="generated", mode=mode, budget=plan["budget"], quality=plan["quality"],
                enumeration_cap=plan["enumeration_cap"], trial_tag=tag)


def prepare(plan):
    fields(plan, "/study", ("schema", "generator", "seeds", "repeats", "modes", "order", "tiers",
                            "quality", "budget", "enumeration_cap"))
    require(plan["schema"] == SCHEMA and plan["generator"] == "deadline-prefix.v1" and
            plan["order"] == "cyclic.v1", "/schema", "paired cyclic allocation study", plan["schema"])
    modes, seeds, tiers = plan["modes"], plan["seeds"], plan["tiers"]
    require(modes == list(MODES), "/modes", list(MODES), modes)
    require(type(seeds) is list and len(seeds) >= 2 and all(type(n) is int and n >= 0 for n in seeds)
            and len(set(seeds)) == len(seeds), "/seeds", "distinct natural seeds", seeds)
    repeats = scalar("Nat", plan["repeats"], "/repeats")
    require(repeats >= 2, "/repeats", "at least two observations per input", repeats)
    require(type(tiers) is list and len(tiers) >= 3, "/tiers", "at least three sizes", "invalid")
    validate(_request(plan, {}, modes[0], "0"*64))
    template = load(study.TEMPLATE)
    cases, specs, schedule = [], {}, []
    previous = 0
    for tier_id, tier in enumerate(tiers):
        for seed in seeds:
            data = study.generate(template, tier, seed)
            cells = tier["orders"]*tier["buckets"]
            require(cells > previous, "/tiers", "strictly increasing sizes", tier_id)
            if tier_id == 0:
                require(tier["buckets"]**tier["orders"] <= min(10000, plan["enumeration_cap"]),
                        "/tiers/0", "independent exhaustive calibration", cells)
            case = identity("allocation.input", data)
            # Source metadata includes the seed. Detect repeated mathematical
            # instances separately, even when their provenance differs.
            math_id = identity("allocation.instance", {k: v for k, v in data.items() if k != "provenance"})
            cases.append(dict(tier=tier_id, seed=seed, input=case, instance=math_id))
            specs[case] = data
        previous = cells
        for rep in range(repeats):
            for j in range(len(seeds)):
                i = (j+rep) % len(seeds)
                case = cases[tier_id*len(seeds)+i]
                shift = (tier_id+2*i+rep) % len(modes)
                for mode in modes[shift:]+modes[:shift]:
                    schedule.append(dict(tier=tier_id, seed=case["seed"], input=case["input"],
                                         repeat=rep, mode=mode))
    manifest = dict(plan=plan, template=identity("template", template), cases=cases, schedule=schedule,
                    queues={k: list(v) for k, v in MODES.items()}, threads=1)
    manifest["id"] = identity("allocation.schedule.v2", manifest)
    return manifest, specs


def _measure(request, row):
    """Account for completed phases only. A killed attempt is not a zero-cost solve."""
    budget = validate(request)
    worker, summary = row["worker"], row["summary"]
    elapsed = worker["elapsed_ns"]
    require(type(elapsed) is int and elapsed >= 0, "/elapsed", "natural nanoseconds", elapsed)
    peak = worker["peak_worker_bytes"]
    require(peak is None or type(peak) is int and peak >= 0, "/peak", "nonnegative bytes", peak)
    outcome = worker["interruption"] or summary["stop"]
    if elapsed > budget.end and not worker["interruption"]:
        outcome = "timeout"
    state = worker["state"]
    charges = dict.fromkeys(MEASUREMENTS[3:])
    network = matched = False
    replayed = 0
    completed = []
    if state:
        timing = state["timing"]
        events = state["report"]["ledger"]["events"]
        deliveries = [e for e in events if "source" in e]
        for key in ("startup_and_transfer_ns", "conversion_ns", "model_ns"):
            charges[key] = scalar("Nat", timing[key], "/timing/"+key)
        attempts = timing["attempts"]
        sequence = tuple(a["source"] for a in attempts)
        require(sequence == MODES[request["mode"]][:len(sequence)], "/attempts", "queue prefix", sequence)
        previous = sum(x for x in charges.values() if x is not None)
        sent = 0
        for i, a in enumerate(attempts):
            start = scalar("Nat", a["start_ns"], "/start")
            end = scalar("Nat", a.get("end_ns", elapsed), "/end")
            require(previous <= start <= end <= elapsed, "/attempts", "monotone within total time", i)
            previous = end
            cost = 0
            for key in ("recheck_ns", "build_ns", "solve_ns", "recovery_and_verify_ns"):
                if key in a:
                    cost += scalar("Nat", a[key], "/attempts/"+key)
                    charges[key] = (charges[key] or 0)+a[key]
            require(cost <= end-start, "/attempts", "disjoint phase charges", i)
            if "recheck_ns" in a:
                want = sent if request["mode"] == "no_reuse" else 0
                require(type(a["replayed_events"]) is int and a["replayed_events"] == want,
                        "/recheck", "actual previous ledger event count", i)
                replayed += want
            if "build_ns" in a:
                built = a["source"] == "network"
                method = state["report"]["revisions"].get("method") if built else None
                require(a["network_built"] is built and a["matched_method"] == method and
                        bool(method) == (built and request["mode"] != "no_catalog"),
                        "/build", "observed network and method match the arm", i)
                network |= built
                matched |= bool(method)
            if "solve_ns" in a:
                require(sent < len(deliveries), "/events", "corresponding ledger event", i)
                e = deliveries[sent]
                require(e["source"] == a["source"] and a["status"] == e["status"] and
                        start <= e["arrived_ns"] <= e["finished_ns"] <= end and
                        a["recovery_and_verify_ns"] == e["finished_ns"]-e["arrived_ns"],
                        "/events", "checked source and verification time", i)
                sent += 1
            if "status" in a:
                completed.append(a["source"])
            else:
                require(i == len(attempts)-1 and worker["interruption"] is not None,
                        "/attempts", "interrupted final phase", i)
        require(sent == len(deliveries), "/events", "no omitted sources", sent)
        if outcome == "exhausted":
            require(tuple(completed) == MODES[request["mode"]], "/attempts", "finished queue", completed)
    unassigned = elapsed-sum(x for x in charges.values() if x is not None)
    require(unassigned >= 0, "/elapsed", "total includes every measured phase", unassigned)
    pair = summary["upper_pair"]
    admitted = outcome in SUCCESS
    if admitted:
        require(pair is not None and summary["quality"]["reached"] and
                summary["first_feasible_ns"] < budget.end, "/quality", "timely verified objectives", outcome)
    return dict(outcome=outcome, admitted=admitted, verified_stop=summary["stop"], score=pair,
                upper=summary["upper"], lower=summary["lower"], first_feasible_ns=summary["first_feasible_ns"],
                elapsed_ns=elapsed, peak_worker_bytes=peak, unassigned_ns=unassigned, **charges,
                network_built=network, catalog_matched=matched, replayed_events=replayed)


def distribution(values):
    observed = [v for v in values if v is not None]
    if not observed:
        return dict(n=0, minimum=None, median_low=None, maximum=None)
    return dict(n=len(observed), minimum=min(observed), median_low=median_low(observed), maximum=max(observed))


def _group(rows):
    return dict(n=len(rows), outcomes=dict(Counter(r["outcome"] for r in rows)),
                admitted=sum(r["admitted"] for r in rows),
                feasible=sum(r["score"] is not None for r in rows),
                network_builds=sum(r["network_built"] for r in rows),
                catalog_matches=sum(r["catalog_matched"] for r in rows),
                replayed_events=sum(r["replayed_events"] for r in rows),
                measurements={k: distribution(r[k] for r in rows) for k in MEASUREMENTS})


def compare(left, right):
    """Pair only identical inputs and repeat slots. Positive means the right arm used more."""
    pairs, counts = [], Counter()
    require(left.keys() == right.keys(), "/pairs", "same seed and repeat slots", "mismatch")
    for key, a in left.items():
        b = right[key]
        require(a["input"] == b["input"], "/pairs", "same input", key)
        if not a["admitted"] or not b["admitted"]:
            counts["lost" if a["admitted"] else "gained" if b["admitted"] else "neither"] += 1
            continue
        cost, moved = [y-x for x, y in zip(a["score"], b["score"])]
        counts["better" if b["score"] < a["score"] else "worse" if b["score"] > a["score"] else "tie"] += 1
        pairs.append(dict(seed=a["seed"], repeat=a["repeat"], cost_delta=cost, moved_delta=moved,
                          elapsed_delta_ns=b["elapsed_ns"]-a["elapsed_ns"],
                          first_delta_ns=b["first_feasible_ns"]-a["first_feasible_ns"]))
    return dict(n=len(left), common=len(pairs), deltas=pairs or None,
                **{k: counts[k] for k in ("lost", "gained", "neither", "better", "worse", "tie")})


def summarize(manifest, rows):
    plan = manifest["plan"]
    modes, seeds = plan["modes"], plan["seeds"]
    results, calibration = [], []
    for tier, size in enumerate(plan["tiers"]):
        subset = [r for r in rows if r["tier"] == tier]
        groups = {m: {(r["seed"], r["repeat"]): r for r in subset if r["mode"] == m} for m in modes}
        for seed in seeds:
            same = [r for r in subset if r["seed"] == seed]
            lower = [r["lower"] for r in same if r["lower"] is not None]
            upper = [r["upper"] for r in same if r["upper"] is not None]
            if lower and upper:
                require(max(lower) <= min(upper), "/bounds", "compatible across modes and repeats", seed)
            if tier == 0:
                for rep in range(plan["repeats"]):
                    a, b = (groups[m][seed, rep] for m in ("direct", "flow"))
                    ok = a["outcome"] == b["outcome"] == "optimal" and a["score"] == b["score"]
                    calibration.append(dict(seed=seed, repeat=rep, passed=ok))
        arms = {}
        for mode, by_key in groups.items():
            same = list(by_key.values())
            within = [dict(seed=seed, **_group([r for r in same if r["seed"] == seed])) for seed in seeds]
            between = {k: distribution([w["measurements"][k]["median_low"] for w in within])
                       for k in MEASUREMENTS}
            arms[mode] = dict(**_group(same), within=within, between=between)
        contrasts = {}
        for a, b in [("direct", "flow"), ("direct", "cooperative"), ("flow", "cooperative"),
                     *(("cooperative", m) for m in modes[3:])]:
            contrasts[a+" -> "+b] = compare(groups[a], groups[b])
        unique = {c["instance"] for c in manifest["cases"] if c["tier"] == tier}
        results.append(dict(size=size, distinct_instances=len(unique), arms=arms, contrasts=contrasts))
    return dict(trials=len(rows), admitted=sum(r["admitted"] for r in rows), calibration=calibration,
                calibrated=all(r["passed"] for r in calibration), tiers=results)


def repeated(plan, saved=None, *, expected=None, registration=None):
    manifest, specs = prepare(plan)
    if expected is not None:
        require(expected == manifest["id"], "/schedule", expected, manifest["id"])
    env = study.environment()
    if saved is not None:
        keys = ("schema", "manifest", "environment", "runs", "rows", "summary", "digest")
        if registration is not None:
            keys += ("registration",)
        fields(saved, "/archive", keys)
        require(identity("schedule", saved["manifest"]) == identity("schedule", manifest) and
                type(saved["runs"]) is list and len(saved["runs"]) == len(manifest["schedule"]),
                "/schedule", "same complete schedule", "changed archive")
        env = saved["environment"]
    if registration is not None:
        require(registration["schedule"] == manifest["id"] and
                identity("environment", env) == identity("environment", registration["environment"]),
                "/environment", "registered implementation and hardware", "different")
    runs, rows = [], []
    for i, slot in enumerate(manifest["schedule"]):
        tag = identity("allocation.slot.v2", [manifest["id"], i])
        if registration is not None:
            tag = identity("allocation.registered-slot.v1", [registration["id"], tag])
        request = _request(plan, specs[slot["input"]], slot["mode"], tag)
        archived = None if saved is None else saved["runs"][i]
        if saved is not None:
            require(type(archived) is dict, "/runs", "complete trial", i)
        result = study.trial(request, saved=archived)
        rows.append(dict(**slot, tag=tag, **_measure(request, result)))
        runs.append(result)
    if saved is None:
        require(env == study.environment(), "/environment", "frozen implementation and hardware", "changed")
    archive = dict(schema="orproof.allocation-repetitions.v1", manifest=manifest, environment=env,
                   runs=runs, rows=rows, summary=summarize(manifest, rows))
    if registration is not None:
        archive.update(schema="orproof.allocation-repetitions.v2", registration=registration["id"])
    archive["digest"] = identity("allocation.repetitions", archive)
    if saved is not None and identity("report", archive) != identity("report", saved):
        raise Diagnostic("E_REPLAY", "/study", "regenerated trial matrix and comparisons", "mismatch")
    return archive
