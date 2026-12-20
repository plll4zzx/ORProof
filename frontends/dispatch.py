"""Rehearse a synthetic allocation event stream. No production adapter is connected."""
import argparse
import json
from pathlib import Path
from subprocess import TimeoutExpired

from core.decision import Replay, require
from core.math import Diagnostic, fields, identity, load
from formal.dispatch import certify
from library.allocation.dispatch import Dispatch


def run(task, stream, *, stop=None, state=None, expected=None, saved=None):
    fields(stream, "", ("schema", "events"))
    require(stream["schema"] == "orproof.allocation-events.v1", "/schema", "allocation events", "other")
    events = stream["events"]
    session = Replay(Dispatch(task), events, state=state, expected=expected)
    result = certify(session.run(stop))
    if saved is not None and identity("dispatch.archive", result) != identity("dispatch.archive", saved):
        raise Diagnostic("E_REPLAY", "/report", "identical reconstructed report", "mismatch")
    return result


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task", type=Path)
    parser.add_argument("events", type=Path)
    parser.add_argument("--stop", type=int, help="consume exactly this many input events in total")
    parser.add_argument("--state", type=Path)
    parser.add_argument("--expect-state", help="external checkpoint from the previous run")
    parser.add_argument("--replay", type=Path, help="compare with the complete regenerated receipt")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args(argv)
    try:
        saved = load(args.replay) if args.replay else None
        if args.replay and type(saved) is not dict:
            raise Diagnostic("E_REPLAY", "/report", "saved report", "invalid")
        report = run(load(args.task), load(args.events), stop=args.stop, state=args.state,
                     expected=args.expect_state, saved=saved)
        if args.output:
            with args.output.open("x", encoding="utf8") as stream:
                json.dump(report, stream, separators=(",", ":"))
            print(json.dumps({k: report[k] for k in ("consumed", "checkpoint", "id", "release")}))
        else:
            print(json.dumps(report))
        return 0
    except Diagnostic as exc:
        print(json.dumps(dict(status="rejected", release="withheld", diagnostic=exc.record())))
        return 1
    except (OSError, RuntimeError, ValueError, TimeoutExpired) as exc:
        print(json.dumps(dict(status="open", release="withheld", error=str(exc))))
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
