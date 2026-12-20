"""Rebuild successive theorem plans from named input data and compare proof dependencies."""
import argparse
from copy import deepcopy
import json
import sys

from core.math import Diagnostic, identity, load
from formal.instances import Session
from library.instances import revise

SCHEMA = "orproof.proof-history.v1"


def history(plans, data, *, cold=False, checks=64):
    if not 1 <= len(plans) <= 64:
        raise Diagnostic("E_BUDGET", "/plans", "1..64 revisions", len(plans))
    session = Session()
    revisions = []
    for plan in plans:
        report = revise(session, plan, data, cold=cold, checks=checks)
        report["plan"] = deepcopy(plan)
        revisions.append(report)
    inputs = {name: identity("input", value) for name, value in data.items()}
    return dict(schema=SCHEMA, status=revisions[-1]["status"], inputs=inputs, revisions=revisions)


def compare(current, saved):
    """Archive contents are comparison data only, never used to reconstruct a plan."""
    if type(saved) is not dict or saved.get("schema") != SCHEMA or type(saved.get("revisions")) is not list:
        raise Diagnostic("E_SCHEMA", "/replay", SCHEMA, "invalid history")
    changed = []
    old, new = saved["revisions"], current["revisions"]
    for i in range(max(len(old), len(new))):
        if i >= len(old) or i >= len(new) or type(old[i]) is not dict:
            changed.append(f"/revisions/{i}")
            continue
        for field in sorted(set(old[i]) | set(new[i])):
            if (field not in old[i] or field not in new[i]
                    or identity("field", old[i][field]) != identity("field", new[i][field])):
                changed.append(f"/revisions/{i}/{field}")
    for field in sorted((set(saved) | set(current)) - {"revisions", "replay"}):
        if (field not in saved or field not in current
                or identity("field", saved[field]) != identity("field", current[field])):
            changed.append("/" + field)
    return dict(status="changed" if changed else "matched", changed=changed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", action="append", nargs=2, metavar=("NAME", "FILE"), required=True)
    parser.add_argument("--plan", action="append", required=True, help="Revision, applied in argument order")
    parser.add_argument("--checks", type=int, default=64, help="Maximum new Lean checks per revision")
    parser.add_argument("--cold", action="store_true", help="Disable cross-revision proof reuse")
    parser.add_argument("--replay", help="Independently reconstruct and compare a history")
    args = parser.parse_args()
    try:
        data = {}
        for name, path in args.input:
            if not name.isidentifier() or name in data:
                raise Diagnostic("E_INPUT", "/input", "unique identifier", name)
            data[name] = load(path)
        report = history([load(p) for p in args.plan], data, cold=args.cold, checks=args.checks)
        if args.replay:
            report["replay"] = compare(report, load(args.replay))
            if report["replay"]["status"] != "matched":
                report["replay"]["rebuilt_status"] = report["status"]
                report["status"] = "conflict"
    except Diagnostic as exc:
        report = dict(status="invalid", diagnostic=exc.record())
    except (OSError, UnicodeError) as exc:
        report = dict(status="invalid", diagnostic=dict(code="E_FILE", reason=str(exc)))
    except RecursionError:
        report = dict(status="invalid", diagnostic=dict(code="E_DEPTH", reason="nesting limit"))
    print(json.dumps(report, indent=2, ensure_ascii=True))
    return int(report["status"] != "proved" or report.get("replay", {}).get("status", "matched") != "matched")


if __name__ == "__main__":
    sys.exit(main())
