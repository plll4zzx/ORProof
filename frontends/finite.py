"""Expand an ordered finite model, or independently rebuild a saved expansion."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

from core.finite import REPORT_SCHEMA, expand
from core.math import Diagnostic, identity
from core.wire import MODULE, REPORT


def check(problem, data):
    raw = [MODULE.read(p, loc) for p, loc in ((problem, "/problem"), (data, "/data"))]
    result = expand(MODULE.parse(raw[0], "/problem"), MODULE.parse(raw[1], "/data"))
    result["inputs"] = [sha256(t.encode("utf8")).hexdigest() for t in raw]
    return dict(result, receipt=identity(REPORT_SCHEMA, result))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", type=Path)
    parser.add_argument("data", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--output", type=Path)
    mode.add_argument("--replay", type=Path)
    parser.add_argument("--expect")
    args = parser.parse_args(argv)
    try:
        if (args.replay is not None) != (args.expect is not None):
            raise Diagnostic("E_SCOPE", "/expect", "external digest on replay only", "invalid")
        result = check(args.problem, args.data)
        raw = REPORT.encode(result, "/receipt", newline=True)
        if args.replay:
            saved = REPORT.load(args.replay, "/receipt")
            if (args.expect != result["receipt"] or
                    identity(REPORT_SCHEMA, saved) != identity(REPORT_SCHEMA, result)):
                raise Diagnostic("E_EVIDENCE", "/receipt", "matching expansion and pin", "mismatch")
        else:
            with args.output.open("xb") as out:
                out.write(raw)
        print(json.dumps({k: result[k] for k in ("receipt", "status", "decisions", "translation_proof",
                                                  "family", "acceptance")}))
        return 0
    except Diagnostic as exc:
        print(json.dumps(dict(status="invalid", diagnostic=exc.record())))
    except (OSError, ValueError, RecursionError) as exc:
        print(json.dumps(dict(status="invalid", reason=type(exc).__name__)))
    return 1


if __name__ == "__main__":
    sys.exit(main())
