"""Independently compare the expansion and prove instance translation in Lean."""
import argparse
import json
from pathlib import Path
from subprocess import TimeoutExpired

from checks.finite_semantics import review
from core.finite import REPORT_SCHEMA
from core.math import Diagnostic, identity
from core.wire import MODULE, REPORT
from formal.keyed import certify

SCHEMA = "orproof.keyed-translation.v1"
RATIONAL = "orproof.keyed-rational-translation.v1"
OPTIMUM = "orproof.keyed-optimum.v1"
RATIONAL_OPTIMUM = "orproof.keyed-rational-optimum.v1"


def verify(problem, data, receipt, expected, *, saved=None, pin=None, rational=False, optimum=False):
    schema = RATIONAL if rational else SCHEMA
    if optimum:
        schema = RATIONAL_OPTIMUM if rational else OPTIMUM
    if type(receipt) is not dict or receipt.get("receipt") != expected or identity(
            REPORT_SCHEMA, {k:v for k,v in receipt.items() if k != "receipt"}) != expected:
        raise Diagnostic("E_EVIDENCE", "/expansion", "external digest", "mismatch")
    if saved is not None or pin is not None:
        if type(saved) is not dict or saved.get("id") != pin or identity(
                schema, {k:v for k,v in saved.items() if k != "id"}) != pin:
            raise Diagnostic("E_EVIDENCE", "/report", "external digest", "mismatch")
    proof = certify(problem, data, expected, rational=rational, optimum=optimum)
    comparison = review(MODULE.parse(problem, "/problem"), MODULE.parse(data, "/data"), receipt,
                        optimum=optimum)
    if optimum and identity(schema, proof.get("answer")) != identity(schema, comparison["answer"]):
        raise Diagnostic("E_EVIDENCE", "/answer", "independent source optimum", "mismatch")
    report = dict(schema=schema, proof=proof, comparison=comparison, acceptance="open")
    result = dict(report, id=identity(schema, report))
    if saved is not None and identity(schema, result) != identity(schema, saved):
        raise Diagnostic("E_REPLAY", "/report", "fresh proof", "mismatch")
    return result


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", type=Path)
    parser.add_argument("data", type=Path)
    parser.add_argument("expansion", type=Path)
    parser.add_argument("--expect-expansion", required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--output", type=Path)
    mode.add_argument("--replay", type=Path)
    parser.add_argument("--rational", action="store_true", help="allow exact rational parameters and terms")
    parser.add_argument("--optimum", action="store_true", help="prove an optimum or infeasibility on both models")
    parser.add_argument("--expect")
    args = parser.parse_args(argv)
    try:
        if (args.expect is None) != (args.replay is None):
            raise Diagnostic("E_SCOPE", "/expect", "replay only", "mismatch")
        result = verify(MODULE.read(args.problem, "/problem"), MODULE.read(args.data, "/data"),
                        REPORT.load(args.expansion, "/expansion"), args.expect_expansion,
                        saved=REPORT.load(args.replay, "/report") if args.replay else None, pin=args.expect,
                        rational=args.rational, optimum=args.optimum)
        if args.output:
            payload = REPORT.encode(result, "/report", newline=True)
            with args.output.open("xb") as stream:
                stream.write(payload)
        print(json.dumps(dict(id=result["id"], scope=result["proof"]["scope"],
                              proof=result["proof"]["status"], decisions=result["proof"]["decisions"],
                              feasible=result["comparison"]["feasible"], acceptance="open",
                              **({"answer": result["proof"]["answer"]} if args.optimum else {}))))
        return 0
    except Diagnostic as exc:
        print(json.dumps(dict(status="rejected", code=exc.code, acceptance="open")))
        return 1
    except (OSError, ValueError, ArithmeticError, RecursionError, RuntimeError, TypeError, KeyError, TimeoutExpired):
        print(json.dumps(dict(status="open", acceptance="open")))
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
