"""Run every arm on every supplied host. Only new Lean results count."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

from core.backends import isolated
from core.backends.portfolio import Budget
from core.math import Diagnostic, identity, load
from core.synthesis.ablation import CONTROLS, MAP_CONTROLS, MODES
from core.synthesis.gap import Study
from core.synthesis.reformulation import POLICY

ROOT = isolated.ROOT
CATALOG = ROOT/"library/gap_methods.json"


def _sources():
    paths = [Path(__file__), CATALOG, ROOT/"formal/lean-toolchain"]
    paths.extend((ROOT/"core").rglob("*.py"))
    paths.extend((ROOT/"formal").glob("*.py"))
    paths.extend((ROOT/"formal/ORProof").rglob("*.lean"))
    return {p.relative_to(ROOT).as_posix(): sha256(p.read_bytes()).hexdigest() for p in paths}


def freeze(specs, rules, budget, *, compare_maps=False):
    if type(rules) is not int or rules < 0:
        raise Diagnostic("E_BUDGET", "/rules", "nonnegative integer", rules)
    tasks = [dict(parent=Study(s).parent, spec=s) for s in specs]
    if not tasks or len({t["parent"] for t in tasks}) != len(tasks):
        raise Diagnostic("E_EXPERIMENT", "/tasks", "distinct nonempty hosts", len(tasks))
    return dict(tasks=tasks, modes=list(MODES), controls=list(MAP_CONTROLS if compare_maps else CONTROLS),
                reformulation=POLICY if compare_maps else None,
                rules=rules, limits=vars(budget), python=sys.version, sources=_sources(),
                policy="lean.instance.ratio", selection=["cost", "steps", "route"])


def _cell(task, mode, control, catalog, rules, budget, *, compare_maps=False):
    request = dict(spec=task["spec"], mode=mode, control=control, catalog=catalog, rules=rules,
                   compare_maps=compare_maps)
    run = isolated.run("formal.gap_trial", request, budget)
    state = run.pop("state") or {}
    run["times"] = state.pop("times", {})
    reason = run["interruption"]
    if not reason and run["elapsed_ns"] > budget.end:
        reason = "timeout"
    if not reason and (state.get("phase") != "checked" or state["trace"]["parent"] != task["parent"]):
        raise Diagnostic("E_WORKER", "/trial", "checked original task", state.get("phase"))
    status = reason or state["trace"]["status"]
    return dict(task=task["parent"], mode=mode, control=control, status=status, evidence=state), run


def paired(left, right):
    """Right minus left, per host. Never pool currencies or discard one-sided losses."""
    shared, gained, lost, neither = [], [], [], []
    for key in left:
        a, b = left[key], right[key]
        if a and b:
            shared.append(dict(task=key, cost_delta=b["cost"]-a["cost"], steps_delta=b["steps"]-a["steps"]))
        else:
            (lost if a else gained if b else neither).append(key)
    return dict(common=len(shared), deltas=shared or None, gained=gained, lost=lost, neither=neither,
                regressions=[s["task"] for s in shared if s["cost_delta"] > 0])


def summarize(cells):
    groups, results, contrasts = {}, {}, {}
    for row in cells:
        arm = row["mode"]+"/"+row["control"]
        best = None
        if row["status"] == "proved":
            best = row["evidence"]["result"]["best"]
        groups.setdefault(arm, {})[row["task"]] = best
        summary = results.setdefault(arm, dict(tasks=0, passed=0, programs=0, certificates=0, failures={}))
        summary["tasks"] += 1
        if best:
            summary["passed"] += 1
            for key in ("programs", "certificates"):
                summary[key] += row["evidence"]["result"][key]
        else:
            counts = summary["failures"]
            counts[row["status"]] = counts.get(row["status"], 0)+1
    for arm, scores in groups.items():
        mode, control = arm.split("/")
        baselines = [m+"/"+control for m in MODES[:MODES.index(mode)]]
        if control != "full":
            baselines.append(mode+"/full")
        for base in baselines:
            contrasts[base+" -> "+arm] = paired(groups[base], scores)
    return dict(arms=results, contrasts=contrasts)


def _map_pairs(cells):
    """Compare the mathematical outputs on every route, including insufficient pairs."""
    direct = {(c["task"], c["mode"]): c for c in cells if c["control"] == "no_reformulation"}
    pairs = []

    def decisions(ev):
        trace = ev["trace"]
        nodes = trace["graph"]["nodes"]
        def premise(key):
            node = nodes["apply/"+key]
            return node["status"], node["evidence"].get("value")
        return [(r["action"], r["status"], r["comparison"], premise(r["program"]), premise(r["bound"]))
                for r in trace["routes"]]

    for row in cells:
        if row["control"] != "full":
            continue
        key = row["task"], row["mode"]
        other = direct[key]
        pair = dict(task=key[0], mode=key[1], mapped=row["status"], direct=other["status"])
        pairs.append(pair)
        if any(r["status"] not in ("proved", "open") for r in (row, other)):
            pair["agreement"] = None
            continue
        a, b = row["evidence"], other["evidence"]
        if a["plan"] != b["plan"] or a["trace"]["host"] != b["trace"]["host"]:
            raise Diagnostic("E_EXPERIMENT", "/pair", "same host and program proposals", key)
        mapped, plain = a["result"], b["result"]
        pair.update(agreement=decisions(a) == decisions(b),
                    target_points=mapped["work"]["box_points"], direct_points=plain["work"]["box_points"],
                    overhead=mapped["work"]["reformulation"],
                    extra_declarations=mapped["declarations"]-plain["declarations"])
    return pairs


def experiment(specs, *, rules=64, wall_ms=120000, memory_bytes=4*1024**3, compare_maps=False):
    budget = Budget(wall_ms, 0, memory_bytes)
    manifest = freeze(specs, rules, budget, compare_maps=compare_maps)
    catalog = load(CATALOG)
    cells, observations = [], []
    for task in manifest["tasks"]:
        for control in manifest["controls"]:
            for mode in MODES:
                if _sources() != manifest["sources"]:
                    raise Diagnostic("E_STALE", "/sources", "frozen controller and implementation", "changed")
                row, measure = _cell(task, mode, control, catalog, rules, budget, compare_maps=compare_maps)
                cells.append(row)
                observations.append(measure)
    if _sources() != manifest["sources"]:
        raise Diagnostic("E_STALE", "/sources", "frozen controller and implementation", "changed")
    evidence = dict(manifest=manifest, cells=cells, summary=summarize(cells))
    if compare_maps:
        evidence["summary"]["reformulation"] = _map_pairs(cells)
    receipt = identity("gap.ablation.v1", evidence)
    return dict(schema="orproof.gap-ablation.v1", evidence=evidence, receipt=receipt,
                observations=observations, run=identity("gap.measurements.v1", [receipt, observations]))


def replay(saved, fresh):
    if (not isinstance(saved, dict) or saved.keys() != fresh.keys() or
            saved["schema"] != fresh["schema"] or saved["receipt"] != fresh["receipt"] or
            identity("gap.ablation.v1", saved["evidence"]) != fresh["receipt"] or
            identity("gap.measurements.v1", [saved["receipt"], saved["observations"]]) != saved["run"]):
        raise Diagnostic("E_REPLAY", "/experiment", "same evidence and intact observations", "mismatch")
    return fresh


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tasks", nargs="+", type=Path)
    parser.add_argument("--rules", type=int, default=64)
    parser.add_argument("--wall-ms", type=int, default=120000)
    parser.add_argument("--memory-bytes", type=int, default=4*1024**3)
    parser.add_argument("--reformulation", action="store_true",
                        help="pair automatic affine reformulation with direct bounds in each mode")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--replay", type=Path)
    args = parser.parse_args(argv)
    try:
        saved = load(args.replay) if args.replay else None
        fresh = experiment([load(p) for p in args.tasks], rules=args.rules, compare_maps=args.reformulation,
                           wall_ms=args.wall_ms, memory_bytes=args.memory_bytes)
        if args.replay:
            replay(saved, fresh)
        if args.output:
            with args.output.open("x", encoding="utf8") as stream:
                json.dump(fresh, stream, separators=(",", ":"))
            print(json.dumps(dict(receipt=fresh["receipt"], arms=fresh["evidence"]["summary"]["arms"])))
        else:
            print(json.dumps(fresh))
        interrupted = any(c["status"] not in ("proved", "open") for c in fresh["evidence"]["cells"])
        disagreement = any(pair["agreement"] is False
                           for pair in fresh["evidence"]["summary"].get("reformulation", []))
        return 2 if interrupted or disagreement else 0
    except Diagnostic as exc:
        print(json.dumps(exc.record()))
        return 1
    except (OSError, ValueError) as exc:
        print(json.dumps(dict(error=str(exc))))
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
