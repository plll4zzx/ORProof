"""Gate a synthetic allocation study on a separate, dated capacity inventory."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

from core.math import Diagnostic, identity
from core.measurements import assess, timestamp
from core.wire import MODULE, REPORT
from frontends.production import analyze
from library.allocation.data import UNITS

SCHEMA = "orproof.capacity-study.v1"


def study(task, readings, case, now, scenario=None):
    if (task["schema"] != "orproof.allocation.v1" or task["provenance"]["kind"] != "synthetic"
            or task["scenarios"][case]["parent"] is not None):
        raise Diagnostic("E_SCOPE", "/case", "synthetic base without proposed purchases", case)
    row = task["scenarios"][case]
    cutoff = row["as_of"]
    start = timestamp(task["provenance"]["observed_at"], "/provenance/observed_at")
    end = timestamp(task["provenance"]["valid_until"], "/provenance/valid_until")
    if not start <= timestamp(cutoff, "/as_of") < end:
        raise Diagnostic("E_STALE", "/as_of", "within original snapshot window", cutoff)
    field = "/scenarios/"+case+"/capacity"
    check = assess(readings, subject=identity("allocation-input", task), field=field, keys=task["buckets"],
                   kind="Nat", unit=UNITS["capacity"], cutoff=cutoff, now=now, scenario=scenario)
    blocked = []
    if timestamp(now, "/now") >= end:
        blocked.append("snapshot_expired")
    if check["status"] != "ready":
        blocked.append("measurements")
    output = None
    deadline = None
    if not blocked:
        if identity("vector", check["values"]) != identity("vector", row["capacity"]):
            raise Diagnostic("E_VERSION", field, "matching measured values", "snapshot differs")
        deadline = min(end, timestamp(check["valid_until"], "/valid_until")).isoformat()
        output = analyze(task, case)
        verified = analyze(task, case, evidence=output["evidence"])
        for key in ("status", "snapshot", "flow", "no_deadline", "root", "release"):
            if output[key] != verified[key]:
                raise Diagnostic("E_EVIDENCE", "/"+key, "rechecked flow evidence", "mismatch")
    result = dict(schema=SCHEMA, status="blocked" if blocked else "analyzed", reasons=blocked, case=case,
                  scope=check["scope"], valid_until=deadline, measurements=check, analysis=output,
                  release="withheld", acceptance="open", synthetic=True)
    return dict(result, id=identity(SCHEMA, result))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task", type=Path)
    parser.add_argument("measurements", type=Path)
    parser.add_argument("--case", required=True)
    parser.add_argument("--now", required=True, help="explicit historical decision time, including offset")
    parser.add_argument("--scenario", help="permitted forecast scenario for this study")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--output", type=Path)
    mode.add_argument("--replay", type=Path)
    parser.add_argument("--expect")
    args = parser.parse_args(argv)
    try:
        if (args.replay is not None) != (args.expect is not None):
            raise Diagnostic("E_SCOPE", "/expect", "independent receipt on replay", "invalid")
        raw = [MODULE.read(p, loc) for p, loc in ((args.task, "/task"), (args.measurements, "/measurements"))]
        report = study(MODULE.parse(raw[0], "/task"), MODULE.parse(raw[1], "/measurements"),
                       args.case, args.now, args.scenario)
        report["inputs"] = [sha256(t.encode("utf8")).hexdigest() for t in raw]
        report["receipt"] = identity(SCHEMA, report)
        encoded = REPORT.encode(report, "/receipt", newline=True)
        if args.replay:
            saved = REPORT.load(args.replay, "/receipt")
            if args.expect != report["receipt"] or identity(SCHEMA, saved) != identity(SCHEMA, report):
                raise Diagnostic("E_EVIDENCE", "/receipt", "same scope and regenerated result", "mismatch")
        else:
            with args.output.open("xb") as out:
                out.write(encoded)
        print(json.dumps({k: report[k] for k in ("status", "receipt", "scope", "reasons", "release")}))
        return 0 if report["status"] == "analyzed" else 1
    except Diagnostic as exc:
        print(json.dumps(dict(status="invalid", diagnostic=exc.record(), release="withheld")))
    except (KeyError, TypeError, OSError, ValueError, RecursionError, ArithmeticError) as exc:
        print(json.dumps(dict(status="invalid", reason=type(exc).__name__, release="withheld")))
    return 2


if __name__ == "__main__":
    sys.exit(main())
