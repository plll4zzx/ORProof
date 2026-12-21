"""Prepare a private panel in the evaluator's environment after registration."""
import argparse
import json
from pathlib import Path

from core.math import Diagnostic
from core.problem import declare
from core.synthesis.contacts import signature
from core.synthesis.paired import refs, require
from core.wire import MODULE


def prepare(problem, samples):
    require(type(samples) is list and 0 < len(samples) <= 10000, "E_SPLIT", "/inputs")
    panel = [signature(problem.bind(x)) for x in samples]
    require(refs([x["instance"] for x in panel]), "E_SPLIT", "/inputs")
    return panel


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("problem", "inputs", "output"):
        parser.add_argument("--"+key, type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        panel = prepare(declare(MODULE.load(args.problem, "/problem")), MODULE.load(args.inputs, "/inputs"))
        payload = MODULE.encode(panel, "/panel", newline=True)
        with args.output.open("xb") as out:
            out.write(payload)
        print(json.dumps(dict(status="prepared", size=len(panel), independent_access="unverified")))
        return 0
    except (Diagnostic, OSError, RecursionError, UnicodeError):
        print(json.dumps(dict(status="rejected", independent_access="unverified")))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
