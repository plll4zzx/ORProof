"""Rebuild a trusted synthetic event prefix and every Lean receipt from the initial task."""
import argparse
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
from subprocess import TimeoutExpired

from core.decision import Replay, require
from core.fixed_events import FixedSnapshots, SCHEMA
from core.math import Diagnostic, fields, identity
from core.wire import FRAME, MODULE, REPORT
from formal.semantics import certify


def run(raw, stream, *, state=None, expected=None, stop=None):
    fields(stream, "/stream", ("schema", "origin", "events"))
    events = stream["events"]
    require(stream["schema"] == SCHEMA and type(events) is list and len(events) <= 32,
            "/stream", "up to 32 synthetic events", "unsupported")
    require(sha256(raw).hexdigest() == stream["origin"], "/origin", "original input digest", "changed", "E_SCOPE")
    machine = FixedSnapshots(raw, certify)
    if state is not None and expected is None:
        # Starting without an external checkpoint is only valid for an empty journal.
        expected = identity("agent-workspace.v1", machine.manifest)
    result = Replay(machine, events, state=state, expected=expected).run(stop)
    result["initial"] = machine.proof
    result["inputs"] = dict(task=raw.decode("ascii"), events=deepcopy(events[:result["consumed"]]))
    return dict(result, id=identity(SCHEMA, result))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task", type=Path)
    parser.add_argument("stream", type=Path)
    parser.add_argument("--stop", type=int)
    parser.add_argument("--state", type=Path)
    parser.add_argument("--expect-state")
    parser.add_argument("--expect")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--output", type=Path)
    mode.add_argument("--replay", type=Path)
    args = parser.parse_args(argv)
    try:
        require((args.replay is None) == (args.expect is None) and not (args.replay and args.state)
                and (args.state is not None or args.expect_state is None), "/mode", "pinned replay or run", "mixed")
        if args.output:
            require(not args.output.exists() and args.output != args.state, "/output", "new archive", "occupied")
        if args.replay:
            saved = REPORT.load(args.replay, "/replay")
            require(type(saved) is dict and saved.get("id") == args.expect, "/replay", "external identity", "invalid")
        text = FRAME.read(args.task, "/task")
        FRAME.parse(text, "/task")
        result = run(text.encode(), MODULE.load(args.stream, "/stream"),
                     state=args.state, expected=args.expect_state, stop=args.stop)
        if args.replay:
            require(identity(SCHEMA, saved) == identity(SCHEMA, result), "/replay", "exact reconstruction",
                    "mismatch", "E_REPLAY")
        else:
            payload = REPORT.encode(result, "/report", newline=True)
            with args.output.open("xb") as out:
                out.write(payload)
        print(json.dumps({k: result[k] for k in ("id", "consumed", "checkpoint", "state", "release")}))
        return 0
    except Diagnostic as exc:
        print(json.dumps(dict(status="rejected", code=exc.code, release="withheld")))
        return 1
    except (OSError, ValueError, RuntimeError, TimeoutExpired, RecursionError):
        print(json.dumps(dict(status="open", release="withheld")))
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
