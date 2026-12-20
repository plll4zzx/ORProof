"""Review complete branch requests on one fixed input. One JSON request per line."""
import argparse
import json
from pathlib import Path
from subprocess import TimeoutExpired
import sys

from core.math import Diagnostic, fields, loads
from core.synthesis.branch_bound import ensure
from formal.branch_bound import certify
from formal.branch_cache import Session
from frontends.mps import read_file, record, registered


def review(session, raw, proposal, recipe, message, *, full=False):
    fields(message, "/revision", ("base", "rule", "request"))
    base = message["base"]
    ensure(type(base) is int and base == session.revision, "/base", session.revision, base)
    timing = {}
    receipt = certify(raw, proposal, message["request"], recipe=recipe, session=session,
                      rule=message["rule"], timing=timing)
    result = dict(status="checked", revision=session.revision, id=receipt["id"], timing=timing,
                  proof=session.last, result={k: v for k, v in receipt["tree"].items() if k != "steps"})
    if full:
        result["receipt"] = receipt
    return result


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("source", type=Path, nargs="?")
    source.add_argument("--p0033", type=Path)
    parser.add_argument("--plan", type=Path)
    parser.add_argument("--proposal", type=Path, required=True)
    parser.add_argument("--compare", action="store_true", help="also check each complete module from scratch")
    parser.add_argument("--full", action="store_true", help="include portable replay receipts")
    args = parser.parse_args(argv)
    try:
        raw = registered(read_file(args.p0033))[0] if args.p0033 else read_file(args.source)
        proposal = record(args.proposal)
        recipe = read_file(args.plan) if args.plan else None
    except (OSError, ValueError) as exc:
        print(json.dumps(dict(status="rejected", error=str(exc))))
        return 1
    session = Session(compare=args.compare)
    failed = False
    for line in sys.stdin:
        try:
            response = review(session, raw, proposal, recipe, loads(line), full=args.full)
        except Diagnostic as exc:
            failed = True
            response = dict(status="rejected", revision=session.revision, diagnostic=exc.record())
        except (TimeoutExpired, RuntimeError, OSError, ValueError) as exc:
            failed = True
            response = dict(status="open", revision=session.revision, error=str(exc))
        print(json.dumps(response, separators=(",", ":")), flush=True)
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
