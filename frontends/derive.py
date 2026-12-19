"""Derive parameter conditions, specialize the typed program, and prove it again."""
import argparse
from copy import deepcopy
from fractions import Fraction
import json
from pathlib import Path
import sys

from core.math import Diagnostic, canonical, load
from core.program import lower, run
from formal.projection import verify as check_envelope
from frontends.analysis import inputs
from frontends.bounds import verify as check_program
from frontends.program_text import parse
from library.schedule_flow import schedule_flow
from library.threshold import UNSAVED, derive, premises, proof_task, specialize, threshold

REPORT = "orproof.derivation-report.v1"


def materialize(raw, task, program):
    """Write the structured program at the typed block's path and compile it back."""
    flow = schedule_flow(program)
    block = flow["compare"]
    t = threshold(flow)
    source = deepcopy(raw)
    cursor = source
    for key in block.path.split("/")[1:]:
        cursor = cursor[int(key)] if isinstance(cursor, list) else cursor[key]
    cursor[1][1][1], cursor[1][2][1] = t.numerator, t.denominator
    recompiled = lower(task.contract.problem, source)
    if recompiled.id != program.id:
        raise Diagnostic("E_SUBJECT", block.path, program.id, recompiled.id)
    return source


def verify(program, task, saved=UNSAVED, *, withdrawn=(), limit=100000, local_only=False):
    try:
        candidate, certificate = derive(program, task, saved, withdrawn=withdrawn, limit=limit)
    except Diagnostic as exc:
        if exc.code != "E_OPEN":
            raise
        problem = premises(program, task, withdrawn=withdrawn)
        return dict(schema=REPORT, status="blocked", program_theorem="open", diagnostic=exc.record(),
                    premises=problem.record(), candidate_rejected=False)
    projection = certificate["projection"]
    condition = projection["result"]
    report = dict(schema=REPORT, status="projection_checked", scope="local", certificate=certificate,
                  task=task.id, requested=canonical(task.guarantee.amount),
                  original=program.id, initial=canonical(threshold(schedule_flow(program))),
                  candidate=certificate["candidate"], condition=condition, candidate_rejected=False,
                  program_theorem="open", program_upper=None, tightness="open")
    if not local_only:
        proof = check_envelope(projection)
        report.update(envelope=proof)
        if proof["status"] != "kernel_envelope_checked":
            return dict(report, status="incomplete")
    if candidate is None:
        reason = "withdrawn_premise" if withdrawn else "no_sufficient_parameter"
        return dict(report, status="blocked", reason=reason)
    if local_only:
        return report
    stronger = proof_task(task, condition)
    program_proof = check_program(candidate, stronger, certificate["bounds"])
    report.update(program_proof=program_proof, proof_task=stronger.id, status="incomplete")
    if program_proof["status"] == "kernel_transfer_checked":
        report.update(status="kernel_derivation_checked", scope="specialized_program",
                      program_theorem="proved", program_upper=program_proof["program_upper"])
    return report


def inspect(args):
    task, instances = inputs(args.problem, args.contract, args.analysis, [args.data] if args.data else [])
    raw, _ = parse(Path(args.program).read_text(encoding="utf8"))
    program = lower(task.contract.problem, raw)
    if args.start is not None:
        try:
            value = Fraction(args.start)
        except (ValueError, ZeroDivisionError) as exc:
            raise Diagnostic("E_RANGE", "/start", "positive rational threshold", args.start) from exc
        premises(program, task)
        program = specialize(program, value)
    saved = load(args.replay) if args.replay else UNSAVED
    if type(saved) is dict and saved.get("schema") == REPORT:
        saved = saved.get("certificate")
    report = verify(program, task, saved, withdrawn=args.withdraw, limit=args.limit, local_only=args.local_only)
    if args.emit == "certificate" and report["status"] in ("projection_checked", "kernel_derivation_checked"):
        return report["certificate"]
    if report.get("candidate"):
        candidate = specialize(program, report["condition"]["parameter"])
        if candidate.id != report["candidate"]:
            raise Diagnostic("E_SUBJECT", "/candidate", report["candidate"], candidate.id)
        if args.emit == "program" and report["status"] == "kernel_derivation_checked":
            return materialize(raw, task, candidate)
        if instances:
            report["example"] = dict(before=run(program, task, instances[0]),
                                     after=run(candidate, task, instances[0]))
    if args.emit == "program" and args.local_only:
        raise Diagnostic("E_SCOPE", "/emit", "family proof for program export", "local_only")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--problem", default="examples/two_machines.json")
    parser.add_argument("--contract", default="examples/analysis/b01.json")
    parser.add_argument("--analysis", default="examples/analysis/offline.json")
    parser.add_argument("--program", default="examples/program/move_first.orp")
    parser.add_argument("--data")
    parser.add_argument("--start")
    parser.add_argument("--replay")
    parser.add_argument("--withdraw", action="append", default=[])
    parser.add_argument("--limit", type=int, default=100000)
    parser.add_argument("--local-only", action="store_true")
    parser.add_argument("--emit", choices=("report", "certificate", "program"), default="report")
    args = parser.parse_args()
    try:
        report = inspect(args)
    except Diagnostic as exc:
        report = dict(status="unknown" if exc.code == "E_BUDGET" else "invalid", diagnostic=exc.record())
    except (OSError, UnicodeError, RecursionError) as exc:
        report = dict(status="invalid", diagnostic=dict(code="E_INPUT", reason=str(exc)))
    print(json.dumps(report, ensure_ascii=True, indent=2))
    return int(report.get("status") not in (None, "projection_checked", "kernel_derivation_checked"))


if __name__ == "__main__":
    sys.exit(main())
