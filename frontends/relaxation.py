"""Inspect, verify or replay an LP witness at one integer node."""
import argparse
import json
import sys

from core.math import Diagnostic, canonical, fields, load
from core.problem import declare
from core.search.boxes import Ledger
from core.search.proofs import bundle, replay
from core.search.relaxation import derive, verify_step
from formal.relaxation import verify

CERTIFICATE = "orproof.lp-certificate.v1"
REPORT = "orproof.lp-report.v1"


def inspect(instance, args):
    layout = Ledger(instance).layout
    box = load(args.box) if args.box else canonical(layout.root)
    if type(box) is not list:
        raise Diagnostic("E_REGION", "/box", "list of integer intervals", box)
    if args.replay:
        if args.point:
            raise Diagnostic("E_SCOPE", "/point", "point from replay certificate", "new point")
        cert = load(args.replay)
        if type(cert) is dict and cert.get("schema") == REPORT:
            cert = cert.get("certificate")
        fields(cert, "/certificate", ("schema", "step", "point"))
        if cert["schema"] != CERTIFICATE:
            raise Diagnostic("E_SCHEMA", "/certificate/schema", CERTIFICATE, cert["schema"])
        step, point = cert["step"], cert["point"]
    else:
        model = derive(instance, box)
        if args.witness is None:
            if args.point or args.emit != "report":
                raise Diagnostic("E_WITNESS", "/witness", "witness file", None)
            return model.mapping
        step = model.step(load(args.witness))
        point = load(args.point) if args.point else None
        if args.point and type(point) is not dict:
            raise Diagnostic("E_TYPE", "/point", "decision object", point)
        cert = dict(schema=CERTIFICATE, step=step, point=point)
    transfer = verify_step(instance, step)
    requested = layout.check_box(box, "/box")
    if requested != transfer.model.box:
        raise Diagnostic("E_SCOPE", "/box", box, step["box"])
    root = requested == layout.root
    if point is not None and args.emit == "step":
        raise Diagnostic("E_SCOPE", "/point", "emit a proof to include a separate point", "step")
    result = dict(schema=REPORT, status="bound_checked", transfer=transfer.record(), certificate=cert,
                  scope="root" if root else "node", trust="python_exact")
    if root:
        steps = [step] if point is None else [step, dict(rule="point", point=point)]
        proof = bundle(instance, steps, 0)
        result["integer"] = replay(instance, proof)
    elif point is not None or args.emit == "proof":
        raise Diagnostic("E_REGION", "/box", "root for a standalone region proof", box)
    if not args.python_only:
        try:
            kernel = verify(instance, step)
        except Diagnostic as exc:
            if exc.code not in ("E_BUDGET", "E_ENCODING"):
                raise
            kernel = dict(status="unknown", diagnostic=exc.record())
        result.update(kernel=kernel, status=kernel["status"])
        if kernel["status"] != "kernel_bound_checked":
            return result
    if args.emit == "proof":
        return proof
    if args.emit == "step":
        return step
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem")
    parser.add_argument("--data")
    parser.add_argument("--box")
    inputs = parser.add_mutually_exclusive_group()
    inputs.add_argument("--witness")
    inputs.add_argument("--replay")
    parser.add_argument("--point")
    parser.add_argument("--python-only", action="store_true")
    parser.add_argument("--emit", choices=("report", "step", "proof"), default="report")
    args = parser.parse_args()
    try:
        model = declare(load(args.problem))
        result = inspect(model.bind(load(args.data) if args.data else {}), args)
    except Diagnostic as exc:
        result = dict(status="invalid", diagnostic=exc.record())
    except (OSError, UnicodeError, RecursionError) as exc:
        result = dict(status="invalid", diagnostic=dict(code="E_INPUT", reason=str(exc)))
    print(json.dumps(result, ensure_ascii=True, indent=2))
    return int(result.get("status") not in (None, "bound_checked", "kernel_bound_checked"))


if __name__ == "__main__":
    sys.exit(main())
