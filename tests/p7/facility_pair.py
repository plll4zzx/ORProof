"""Paired CAP study with a fixed input roster, common split budget, and search-free replay."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys
from time import perf_counter_ns

from checks.freeze import verify
from core.math import canonical, identity, load, scalar
from tests.p7 import relocation
from tests.p7.evidence import compare, require
from tests.p7.facility import FOLDER, parse, study
from tests.p7.unweighted import PIN, ROOT

PROTOCOL = "ce29fe9aee0c1e712d4e4d18046ae397463429dd00d7505e1e212f788e8f619b"
DATA = "90ca8a8033cd8f5fc38d79cad1dd3415717b04758647c4d48e269c9ef6f8d4b7"


def stamp(path):
    return sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def inputs(folder):
    require(stamp(FOLDER/"comparison.json") == PROTOCOL and stamp(FOLDER/"inputs.json") == DATA,
            "/protocol", "selection, limits or input digests changed")
    spec = load(FOLDER/"comparison.json")
    files = load(FOLDER/"inputs.json")
    roster, seen = {}, set()
    for name in spec["development"] + spec["inputs"]:
        raw = (folder/(name+".txt")).read_bytes()
        expected = files.get(name) or load(FOLDER/"cap41.json")["sha256"]
        require(sha256(raw).hexdigest() == expected, "/data/"+name, "wrong raw input")
        instance = parse(raw)
        require(instance.id not in seen, "/data/"+name, "duplicate canonical instance")
        seen.add(instance.id)
        if name in spec["inputs"]:
            roster[name] = raw
    return spec, roster


def summarize(spec, trials):
    exact, within, counts = {}, {}, {}
    gaps = {}
    for rule in spec["rules"]:
        runs = trials[rule]
        exact[rule] = sum(r["status"] == "optimal" for r in runs.values())
        within[rule] = sum(r["status"] in ("optimal", "within_bound") for r in runs.values())
        counts[rule] = sum(len(r["nodes"]) for r in runs.values())
        for name in spec["inputs"]:
            r = runs[name]
            gap = None if r["lower"] is None else canonical(
                scalar("Rat", r["upper"], "/upper") - scalar("Rat", r["lower"], "/lower"))
            gaps.setdefault(name, {})[rule] = gap
    lead = max(exact.values())
    return dict(optimal=exact, within=within, nodes=counts, gaps=gaps,
                leaders=[rule for rule in spec["rules"] if exact[rule] == lead])


def paired(spec, roster, saved=None):
    require(list(roster) == spec["inputs"], "/roster", "missing or misordered case")
    rules = spec["rules"]
    runs = {key:{} for key in rules}
    times = {key:{} for key in rules}
    if saved is not None:
        require(type(saved) is dict, "/report", "expected object")
        compare(saved.get("protocol"), spec, "/protocol")
        for field in ("trials", "observed_ns"):
            table = saved.get(field)
            require(type(table) is dict and set(table) == set(rules), "/"+field, "wrong policies")
            for rule in rules:
                require(type(table[rule]) is dict and set(table[rule]) == set(roster),
                        "/"+field+"/"+rule, "incomplete input roster")
    for i,(name,raw) in enumerate(roster.items()):
        # Alternate first policy. Timings are informational, never used to rank results.
        for rule in rules if i % 2 == 0 else reversed(rules):
            record = None
            if saved is not None:
                record = saved["trials"][rule][name]
                require(type(record) is dict, f"/trials/{rule}/{name}", "missing evidence")
            start = perf_counter_ns()
            trial = study(raw, spec["max_splits"], record, rule=rule)
            elapsed = perf_counter_ns()-start
            compare(trial["scope"]["ratio"], spec["target_ratio"], "/ratio")
            if saved is not None:
                elapsed = saved["observed_ns"][rule][name]
                require(type(elapsed) is int and elapsed >= 0, "/observed_ns", "invalid time")
            runs[rule][name], times[rule][name] = trial, elapsed
    report = dict(protocol=spec, trials=runs, observed_ns=times,
                  time_status="unattested_not_ranked", summary=summarize(spec, runs))
    if saved is not None:
        compare(saved, report, "/report")
    return report


def evaluate(folder, saved=None):
    before = verify(expect=PIN)
    require(before["status"] == "unchanged", "/source", "core drift")
    spec, roster = inputs(folder)
    scope = dict(protocol=PROTOCOL, inputs=DATA, baseline=PIN,
                 sources={p.relative_to(ROOT).as_posix():stamp(p) for p in
                          [Path(__file__).resolve(), ROOT/"tests/p7/facility.py", FOLDER/"model.json"]},
                 dataset="public", independent_selection="unverified")
    if saved is not None:
        require(type(saved) is dict and type(saved.get("result")) is dict,
                "/report", "paired evidence missing")
        scope = relocation.replay_scope(scope, saved.get("scope"))
    result = paired(spec, roster, None if saved is None else saved["result"])
    require(before["current"] == verify(expect=PIN)["current"], "/source", "source changed during run")
    report = dict(scope=scope, result=result, evidence=identity("facility-pair", [scope,result["trials"]]))
    if saved is not None:
        compare(saved, report, "/report")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--replay", type=Path)
    args = parser.parse_args()
    try:
        saved = load(args.replay) if args.replay else None
        require(not args.replay or type(saved) is dict, "/report", "expected archived comparison")
        result = evaluate(args.folder, saved)
        print(json.dumps(result, sort_keys=True, separators=(",", ":")))
    except (ValueError, OSError) as exc:
        print(json.dumps(dict(status="rejected", reason=str(exc))))
        sys.exit(2)
