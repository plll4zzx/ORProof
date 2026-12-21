"""Check a fixed-decision input against its typed translation and Lean."""
import argparse
import json
from pathlib import Path
from subprocess import TimeoutExpired

from core.math import Diagnostic, identity
from core.semantics import TranslationMismatch, require
from core.wire import FRAME, REPORT
from formal.semantics import certify
from library.allocation.fixed import crosscheck, project


class _Parser(argparse.ArgumentParser):
    def error(self, message):
        # argparse normally includes the offending option or value on stderr.
        raise Diagnostic("E_ARGUMENT", "/arguments", "valid arguments", "invalid")


def _rejection(exc):
    if isinstance(exc, TranslationMismatch):
        return dict(status="rejected", diagnostic=exc.public)
    # Paths can contain arbitrary JSON keys. Keep only a known input category.
    root = exc.path.split("/", 2)[1] if exc.path.startswith("/") else ""
    trusted = {"arguments", "task", "allocation", "candidate", "prior", "information",
               "policy", "replay", "translation", "transition", "declaration", "commitments", "program"}
    path = "/" + root if root in trusted else "/"
    if exc.code == "E_FUTURE":
        # Only generated indices for action rows and guard references.
        path = exc.path
    return dict(status="rejected", diagnostic=dict(code=exc.code, path=path, redacted=True))


def run(args):
    if args.require_proved_translation:
        raise Diagnostic("E_TRUST", "/translation", "proved decoder and extraction", "open")
    def document(path, loc):
        if path is None:
            return None
        text = FRAME.read(path, loc)
        FRAME.parse(text, loc)
        return text.encode("utf8")

    options = dict(conflict=args.conflict, compare_with=document(args.transition, "/transition"),
                   information=document(args.information, "/information"),
                   commitments=document(args.commitments, "/commitments"),
                   program=document(args.program, "/program"),
                   policy=document(args.policy, "/policy"))
    if args.allocation:
        require(not (args.prior or args.transition or args.candidate), "/allocation", "fixed projection", "override")
        raw = project(args.allocation)
        checked = crosscheck(args.allocation, raw)
        report = dict(schema="orproof.allocation.fixed.v1", projection=checked, receipt=certify(raw, **options))
        report["id"] = identity("allocation-fixed", report)
    else:
        report = certify(document(args.task, "/task"), prior=document(args.prior, "/prior"),
                         candidate=document(args.candidate, "/candidate"), **options)
    if args.replay:
        require(identity("replay",REPORT.load(args.replay, "/replay"))==identity("replay", report),
                "/replay", "identical regenerated report", "mismatch")
    return report


def main(argv=None):
    parser = _Parser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("task", type=Path, nargs="?")
    group.add_argument("--allocation", choices=["A","B","C"], nargs="+")
    previous = parser.add_mutually_exclusive_group()
    previous.add_argument("--prior", type=Path, help="reprove a predecessor's minimum bound")
    previous.add_argument("--transition", type=Path, help="compare an earlier fixed task with this snapshot")
    parser.add_argument("--information", type=Path, help="prove the earliest feasible observation stage")
    parser.add_argument("--commitments", type=Path, help="synthesize irrevocable decisions at given stages")
    parser.add_argument("--program", type=Path, help="verify submitted staged selectors with their read limits")
    parser.add_argument("--policy", type=Path, help="check actions using only information visible at commitment")
    parser.add_argument("--candidate", type=Path, help="compile this input against the original task")
    parser.add_argument("--replay", type=Path, help="recompute and compare the complete JSON report")
    parser.add_argument("--conflict", action="store_true", help="prove an irreducible row subsystem if infeasible")
    parser.add_argument("--require-proved-translation", action="store_true")
    try:
        report = run(parser.parse_args(argv))
    except Diagnostic as exc:
        print(json.dumps(_rejection(exc)))
        return 1
    except (OSError, RuntimeError, TimeoutExpired, ValueError) as exc:
        print(json.dumps(dict(status="open", error=type(exc).__name__)))
        return 2
    print(json.dumps(report, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
