"""Compare pinned public JSP observations across runtimes. No historical replay credit."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import subprocess

from checks.branch_platform import VERSION
from checks.freeze import verify
from checks.run_correspondence import compare_trace, runtime
from core.math import identity
from core.wire import REPORT
from tests.p7 import jsp_replay as jsp
from tests.p7.evidence import ELAPSED, ENVIRONMENT, compare, read_report, require

SCHEMA = "orproof.jsp-correspondence.v1"


def versions(old, local):
    left, right = VERSION.fullmatch(old), VERSION.fullmatch(local)
    require(left and right and left[1] == right[1] and left[3] == right[3],
            "/lean", "changed release or commit")
    return dict(original=old, local=local)


def controls(primary, expected, runtimes):
    """Validate both B03 bindings and constrain Lean variation to the release target."""
    changes = []
    for index, control in enumerate(expected["b03"]["controls"]):
        if "transfer" not in control:
            continue
        archived = primary["b03"]["controls"][index]
        old = archived["proof"]["toolchain"]
        lean = versions(old, control["proof"]["toolchain"])
        control["proof"]["toolchain"] = old
        proof = control["transfer"]
        primal = [jsp.weighted.rational(x) for x in proof["witness"]["primal"]]
        links = {}
        for key, program in (("round_run", jsp.weighted.specialize(primal)), ("dual_run", jsp.weighted.DUAL)):
            row = archived["transfer"][key]
            links[key] = compare_trace(program, jsp.weighted.TASK, proof[key], runtimes, identity("execution", row))
            # Only after checking every field and the old binding independently.
            proof[key]["implementation"] = row["implementation"]
        changes.append(dict(lean=lean, executions=links))
    require(changes, "/b03", "missing transfer control")
    return changes


def compare_runs(main, tuned, primary, repair, runtimes):
    """Second local executions link each original digest to a complete current trace."""
    expected, selected = deepcopy((main, tuned), {id(x): x for x in (ELAPSED, ENVIRONMENT)})
    links = []
    instances = {row["id"]: jsp.MODEL.bind(jsp.jobs.read_fixture(row)) for row in jsp.MANIFEST["instances"]}

    def check(phase, name, program, current, past):
        trace = jsp.run(program, jsp.TASK, instances[name], fuel=current["fuel"], limit=1)
        link = compare_trace(program, jsp.TASK, trace, runtimes, past["trace"])
        compare(current["trace"], link["local"], "/local/trace")
        links.append(dict(link, phase=phase, case=name, program=program.id, fuel=current["fuel"]))
        current["trace"] = link["original"]

    for i, job in enumerate(expected["jobs"]):
        for phase in ("primary", "extended"):
            for key, row in job[phase].items():
                check(phase, job["id"], jsp.PROGRAMS[key], row, primary["jobs"][i][phase][key])
    for i, (_, _, revision) in enumerate(jsp.dispatch_repair.candidates()):
        check("tuning", "dmu41", revision.program, selected["trials"][i]["run"], repair["trials"][i]["run"])
    decision = selected["decision"]
    decision["traces"] = [trial["run"]["trace"] for trial in selected["trials"]]
    del decision["id"]
    decision["id"] = identity("post-selection.v1", decision)
    for name, row in selected["retest"].items():
        check("retest", name, jsp.dispatch_repair.WINNER, row, repair["retest"][name])
    transfer = controls(primary, expected, runtimes)
    for role, raw, rebuilt in (("primary", primary, expected), ("repair", repair, selected)):
        compare({k:v for k,v in raw.items() if k != "frozen"}, rebuilt, "/"+role)
    return links, transfer


def derive(primary_pin, repair_pin, baseline, source):
    primary, p = read_report(jsp.RECEIPTS/"jsp-report.json")
    repair, r = read_report(jsp.RECEIPTS/"jsp-repair.json")
    require((p, r) == (primary_pin, repair_pin), "/receipts", "external archive hashes required")
    require(baseline == jsp.PIN and verify(expect=baseline)["current"] == source,
            "/source", "external protected and complete source identities required")
    jsp.preflight(primary, repair, None)
    for role, raw in (("primary", primary), ("repair", repair)):
        require(identity("jsp.freeze", raw["frozen"]) == jsp.HISTORY[role], "/"+role, "wrong historical inventory")
    runtimes = runtime(primary["host"]["python"], jsp.archive_sources(jsp.interpreter()), jsp.ARCHIVE_RUNTIME)
    frozen, main, tuned, _ = jsp.reconstruct(historical=False)
    links, transfer = compare_runs(main, tuned, primary, repair, runtimes)
    require(verify(expect=baseline) == frozen and frozen["current"] == source, "/source", "inputs changed")
    summary = jsp.summarize(main, tuned, dict(primary="unverified", repair="unverified"), frozen)
    require(len(links) == len(summary["attempts"]), "/attempts", "missing correspondence")
    report = dict(schema=SCHEMA, baseline=baseline, source=source, original=dict(primary=p, repair=r),
                  runtimes=runtimes, links=links, controls=transfer, local=summary,
                  historical_decision=repair["decision"]["id"], status="observations_match",
                  original_replay="not_claimed", acceptance="open", release="withheld")
    return dict(report, id=identity(SCHEMA, report))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("primary", "repair", "baseline", "source"):
        parser.add_argument("--"+name, required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--create", type=Path)
    mode.add_argument("--replay", type=Path)
    parser.add_argument("--expect")
    args = parser.parse_args(argv)
    try:
        require((args.replay is None) == (args.expect is None), "/expect", "pin only on replay")
        if args.replay:
            saved = REPORT.load(args.replay, "/saved")
            require(saved["id"] == args.expect == identity(SCHEMA, {k:v for k,v in saved.items() if k != "id"}),
                    "/saved", "archive identity")
        report = derive(args.primary, args.repair, args.baseline, args.source)
        if args.replay:
            compare(saved, report, "/saved")
        else:
            data = REPORT.encode(report, "/report", newline=True)
            with args.create.open("xb") as out:
                out.write(data)
        print(json.dumps(dict(id=report["id"], status=report["status"], attempts=len(report["links"]),
                              original_replay="not_claimed", acceptance="open")))
        return 0
    except (ValueError, KeyError, TypeError, IndexError, RuntimeError, OSError,
            AssertionError, subprocess.SubprocessError) as exc:
        print(json.dumps(dict(status="rejected", path=getattr(exc, "path", "/"), reason=str(exc)[:200])))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
