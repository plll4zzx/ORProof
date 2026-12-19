"""Apply agent patches, replay concrete failures and verify derived revisions."""
import argparse
import json
import sys

from core.math import Diagnostic, load
from core.synthesis.queue import FRESH
from frontends.analysis import inputs
from frontends.derive import verify
from library.schedule_search import schedule_queue, schedule_space

REPORT = "orproof.synthesis-report.v1"
DEFAULTS = ["examples/analysis/"+x+".json" for x in ("bad_order", "three_equal", "empty")]


def prove(task, checkpoint, revisions):
    results = {}
    screened = {r["revision"]["id"] for r in checkpoint["records"] if r["status"] == "screened"}
    for record in checkpoint["records"]:
        expansion = record["expansion"]
        if not expansion or expansion["status"] != "derived" or expansion["target"] not in screened:
            continue
        parent = revisions[record["revision"]["id"]]
        child = revisions[expansion["target"]]
        if child.id in results and results[child.id]["status"] == "kernel_derivation_checked":
            continue
        proof = verify(parent.program, task, expansion["certificate"],
                       limit=checkpoint["scope"]["limits"]["limit"])
        if proof.get("candidate") != child.program.id:
            raise Diagnostic("E_SUBJECT", "/proof", child.program.id, proof.get("candidate"))
        proof.pop("certificate")  # Kept with the expansion that generated this candidate.
        results[child.id] = dict(parent=parent.id, **proof)
    return results


def inspect(args):
    task, instances = inputs(args.problem, args.contract, args.analysis, args.data or DEFAULTS)
    space = schedule_space(task, load(args.seed))
    if args.inspect:
        return space.inspect()
    patches = [load(p) for p in args.patch or ["examples/synthesis/scan.patch.json"]]
    queue = schedule_queue(space, instances, patches, points=[load(p) for p in args.hint],
                           paths=args.paths, limit=args.limit, fuel=args.fuel)
    saved = FRESH
    if args.replay or args.resume:
        saved = load(args.replay or args.resume)
        if type(saved) is dict and saved.get("schema") == REPORT:
            saved = saved.get("checkpoint")
    checkpoint, revisions = queue.run(0 if args.replay else args.budget, saved)
    if args.emit == "checkpoint":
        return checkpoint
    proofs = {} if args.screen_only else prove(task, checkpoint, revisions)
    checked = [k for k, v in proofs.items() if v["status"] == "kernel_derivation_checked"]
    if args.emit == "program":
        eligible = [k for k in checked if args.revision is None or k == args.revision]
        if len(eligible) != 1:
            raise Diagnostic("E_SCOPE", "/emit", "one proved revision", eligible)
        return revisions[eligible[0]].source
    status = "paused" if checkpoint["pending"] else (
        "proved" if checked else "screen_only" if args.screen_only else "open")
    return dict(schema=REPORT, status=status, checkpoint=checkpoint, proofs=proofs,
                proved=checked, selected=None, evaluation="training_only")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--problem", default="examples/two_machines.json")
    parser.add_argument("--contract", default="examples/analysis/b01.json")
    parser.add_argument("--analysis", default="examples/analysis/offline.json")
    parser.add_argument("--seed", default="examples/program/greedy.json")
    parser.add_argument("--patch", action="append", help="Ordered edits against already declared revisions")
    parser.add_argument("--data", action="append", help="Training input, replaces default training set")
    parser.add_argument("--hint", action="append", default=[], help="Abstract point for analysis only")
    parser.add_argument("--budget", type=int, default=100, help="Additional candidates to screen")
    parser.add_argument("--paths", type=int, default=1000)
    parser.add_argument("--fuel", type=int, default=100000)
    parser.add_argument("--limit", type=int, default=100000)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--inspect", action="store_true")
    mode.add_argument("--replay", help="Verify a saved prefix without advancing the queue")
    mode.add_argument("--resume", help="Verify and continue a saved prefix")
    parser.add_argument("--screen-only", action="store_true")
    parser.add_argument("--emit", choices=("report", "checkpoint", "program"), default="report")
    parser.add_argument("--revision", help="Specific proved revision to export")
    try:
        result = inspect(parser.parse_args())
    except Diagnostic as exc:
        result = dict(status="invalid", diagnostic=exc.record())
    except (OSError, UnicodeError, RecursionError) as exc:
        result = dict(status="invalid", diagnostic=dict(code="E_INPUT", reason=str(exc)))
    print(json.dumps(result, ensure_ascii=True, indent=2))
    return int(result.get("status") in ("invalid", "open"))


if __name__ == "__main__":
    sys.exit(main())
