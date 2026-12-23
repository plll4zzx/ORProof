"""Export a retained M3 report. No generation or proof authority here."""
import argparse
import csv
import json
from pathlib import Path

from core.math import identity
from tests.p7.research_matrix import SCHEMA, check, grid, summary


def rows(report):
    evidence = report["evidence"]
    plan, cells = evidence["plan"], evidence["cells"]
    check(summary(plan, cells) == evidence["summary"], "changed summary")
    for (task, mode, control), cell, obs in zip(grid(plan), cells, report["observations"], strict=True):
        ev = cell["evidence"]
        trace = ev.get("trace", {})
        work = trace.get("work", {})
        times = obs["times"]
        completed = cell["status"] in ("proved", "open")
        result = ev["result"] if completed else {}
        best = result.get("best")
        check((cell["status"] == "proved") == bool(best), "inconsistent selection")
        if completed:
            check(not obs["interruption"] and obs["exit_code"] == 0 and ev["phase"] == "checked"
                  and trace["status"] == cell["status"] and trace["parent"] == task["parent"]
                  and trace["graph"]["budget"] == plan["limits"]["rules"]
                  and work["rule_attempts"] <= plan["limits"]["rules"]
                  and obs["elapsed_ns"] <= plan["limits"]["wall_ms"]*10**6
                  and 0 < obs["peak_sampled_bytes"] <= plan["limits"]["sampled_rss_bytes"]
                  and obs["with_children"] > 0, "invalid execution or measurement")
        pairs = {r["name"]: r["comparison"] for r in trace.get("routes", [])}
        chosen = pairs[best["name"]] if best else {}
        available = [v for v in pairs.values() if "upper" in v and "lower" in v]
        feasible = min(available, key=lambda v: v["upper"], default={})
        yield dict(task=task["path"], mode=mode, control=control, status=cell["status"],
                   ratio=task["spec"]["ratio"], unit=task["spec"]["model"]["unit"],
                   attempted_routes=len(pairs), certified_programs=result.get("programs", 0),
                   certificates=result.get("certificates", 0), best_verified_cost=chosen.get("upper"),
                   supporting_lower=chosen.get("lower"), program=(best or {}).get("program"),
                   method=(best or {}).get("choice", {}).get("method"), steps=(best or {}).get("steps"),
                   point=json.dumps(chosen.get("point")), lowest_compared_cost=feasible.get("upper"),
                   strongest_compared_lower=max((v["lower"] for v in available), default=None),
                   lookups=len(ev.get("plan", {}).get("lookups", [])),
                   maps=work.get("reformulation", {}).get("proposals", 0), points=work.get("box_points"),
                   rule_attempts=work.get("rule_attempts"), declarations=result.get("declarations"),
                   lower_proofs=result.get("lower_proofs"), upper_proofs=result.get("upper_proofs"),
                   first_feasible_ns=times.get("first_feasible_ns"), certified_ns=times.get("certified_ns"),
                   generation_ns=times.get("generation_ns"), emit_ns=times.get("emit_ns"),
                   verification_ns=times.get("verification_ns"), wall_ns=obs["elapsed_ns"],
                   peak_sampled_bytes=obs["peak_sampled_bytes"], samples=obs["samples"],
                   missed=obs["missed"], exit_code=obs["exit_code"], interruption=obs["interruption"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("--expect", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    report = json.loads(args.report.read_bytes())
    check(identity(SCHEMA, report) == args.expect, "wrong independent report digest")
    data = list(rows(report))
    with args.output.open("x", newline="", encoding="utf8") as stream:
        writer = csv.DictWriter(stream, fieldnames=data[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(data)


if __name__ == "__main__":
    main()
