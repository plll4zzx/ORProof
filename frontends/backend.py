"""Generate or replay external solver evidence, preserving untrusted observations."""
import argparse
import json
import sys
from time import perf_counter_ns

from core.backends import CAPABILITIES, RAW, REPORT, audit, replay, scope, solve
from core.math import Diagnostic, load
from core.problem import declare
from core.backends.model import estimate, prepare
from formal.backend import verify


def inspect(args):
    instance = declare(load(args.problem)).bind(load(args.data) if args.data else {})
    external = args.replay or args.response
    if external and (args.timeout_ms is not None or args.candidate_only or args.emit in ("mapping", "raw")):
        raise Diagnostic("E_SCOPE", "/input", "solve options only for a fresh request", external)
    if args.emit == "mapping":
        model = prepare(instance)
        rows = [[j for j, x in enumerate(row) if x] for row in model.lp.matrix]
        return dict(capabilities=CAPABILITIES, scope=scope(model, args.unit), size=estimate(instance),
                    nonzero_columns=rows, model=model.mapping)
    if args.replay:
        cert = load(args.replay)
        if type(cert) is dict and cert.get("schema") == REPORT:
            cert = cert.get("certificate")
        start = perf_counter_ns()
        result = replay(instance, cert, unit=args.unit)
    else:
        raw = load(args.response) if args.response else solve(
            instance, unit=args.unit, dual=not args.candidate_only,
            timeout_ms=10000 if args.timeout_ms is None else args.timeout_ms)
        if args.emit == "raw":
            return raw
        start = perf_counter_ns()
        result = audit(instance, raw, unit=args.unit)
    result["audit_ns"] = perf_counter_ns()-start
    if result["conclusion"] == "unknown":
        return result
    if not args.python_only:
        start = perf_counter_ns()
        proof = verify(instance, result["certificate"], unit=args.unit)
        result.update(kernel=proof, status=proof["status"], kernel_ns=perf_counter_ns()-start)
        if proof["status"] != "kernel_evidence_checked":
            return result
    if args.emit == "certificate":
        return result["certificate"]
    if args.emit == "proof" and result["proof"]:
        return result["proof"]
    if args.emit == "exit" and result["conclusion"] == "optimal":
        return dict(kind="solution", point=result["point"], certificate=result["proof"])
    if args.emit != "report":
        result.update(status="unknown", reason="insufficient_evidence_for_"+args.emit)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem")
    parser.add_argument("--data")
    parser.add_argument("--unit", default="cost")
    parser.add_argument("--timeout-ms", type=int)
    parser.add_argument("--candidate-only", action="store_true")
    inputs = parser.add_mutually_exclusive_group()
    inputs.add_argument("--response")
    inputs.add_argument("--replay")
    parser.add_argument("--python-only", action="store_true")
    parser.add_argument("--emit", choices=("mapping", "raw", "report", "certificate", "proof", "exit"),
                        default="report")
    args = parser.parse_args()
    try:
        result = inspect(args)
    except Diagnostic as exc:
        result = dict(status="unknown" if exc.code == "E_BUDGET" else "invalid", diagnostic=exc.record())
    except (OSError, UnicodeError, RecursionError) as exc:
        result = dict(status="invalid", diagnostic=dict(code="E_INPUT", reason=str(exc)))
    print(json.dumps(result, ensure_ascii=True, indent=2))
    if args.emit == "raw" and result.get("schema") == RAW:
        return 0
    return int(result.get("status") not in (None, "instance_checked", "kernel_evidence_checked"))


if __name__ == "__main__":
    sys.exit(main())
