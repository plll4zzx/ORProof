"""Freeze a proved training choice, evaluate it once, or independently replay a round."""
import argparse
import json
from pathlib import Path
import sqlite3
import sys

from core.math import Diagnostic, canonical, load
from core.synthesis.evaluation import Experiment, validate
from core.synthesis.rounds import Round, SingleOpenRound
from frontends.analysis import inputs
from frontends.synthesize import DEFAULTS, prove
from library.schedule_search import schedule_queue, schedule_space
from library.threshold import proof_task

RULE = "orproof.schedule-selection.v1"
EXAMPLES = Path("examples/synthesis")


def certify(task, checkpoint, revisions):
    """The fresh envelope proves the requested ratio follows from the specialized bound."""
    checked = {}
    for key, report in prove(task, checkpoint, revisions).items():
        if report["status"] != "kernel_derivation_checked":
            checked[key] = dict(status="open", evidence=report)
            continue
        program = revisions[key].program
        stronger = proof_task(task, report["condition"])
        transfer = report["program_proof"]
        receipt = transfer["kernel"]["receipt"]
        goal = receipt["abstract"]
        if not (report["task"] == task.id and report["candidate"] == program.id
                and report["proof_task"] == stronger.id and report["program_theorem"] == "proved"
                and report["program_upper"] == canonical(stronger.guarantee.amount)
                and report["envelope"]["status"] == "kernel_envelope_checked"
                and transfer["status"] == "kernel_transfer_checked"
                and receipt["backend"]["status"] == "proved" and receipt["translations"]["membership"] == "proved"
                and goal["program"] == program.id and goal["contract"] == stronger.contract.id
                and goal["problem"] == task.contract.problem.id and goal["domain"] == "family"
                and goal["actions"] == "all" and goal["computation"] == task.computation.id):
            raise Diagnostic("E_SUBJECT", "/proof/"+key, "kernel proof for this task and revision", "mismatch")
        checked[key] = dict(status="proved", task=task.id, program=program.id, evidence=report)
    return checked


def experiment(task, training, seed, patches, policy):
    options = validate(policy, task)
    queue = schedule_queue(schedule_space(task, seed), training, patches, **options)
    return Experiment(queue, policy, certify, RULE)


def inspect(args):
    if args.single_open and args.full:
        raise Diagnostic("E_SCOPE", "/full", "single-open summary without input values", "full")
    if args.single_open and args.action in ("manifest", "run"):
        raise Diagnostic("E_SCOPE", "/stage", "separate freeze and evaluation", args.action)
    pinned = args.single_open and args.action in ("evaluate", "replay", "audit")
    if (args.expect is not None) != pinned or (args.action == "audit" and not args.single_open):
        raise Diagnostic("E_SCOPE", "/pin", "pin for single-open evaluate, replay or audit", "invalid")
    task, training = inputs(args.problem, args.contract, args.analysis, args.data or DEFAULTS)
    if args.action == "manifest":
        raw = load(args.held_out)
        if type(raw) is not list:
            raise Diagnostic("E_SPLIT", "/held_out", "input array", raw)
        return dict(task=task.id, training=[x.id for x in training],
                    held_out=[task.contract.problem.bind(x).id for x in raw])
    if not args.round:
        raise Diagnostic("E_NAME", "/round", "host round name", args.round)
    paths = args.patch or [EXAMPLES/"scan.patch.json", EXAMPLES/"constant.patch.json"]
    plan = experiment(task, training, load(args.seed), [load(p) for p in paths], load(args.policy))
    if args.db is None:
        Path(".tools").mkdir(exist_ok=True)
    protocol = SingleOpenRound if args.single_open else Round
    options = dict(expected=args.expect) if pinned else {}
    session = protocol(args.db or ".tools/selection.sqlite", args.round, plan)

    def held_out():
        return load(args.held_out)

    if args.action == "audit":
        return session.audit(**options)
    if args.action == "run":
        report = session.start(held_out)
    elif args.action == "freeze":
        report = session.start()
    elif args.action == "evaluate":
        report = session.evaluate(held_out, **options)
    else:
        report = session.replay(**options)
    if args.emit_program:
        selected = report["freeze"]["selected"]
        if report["status"] != "evaluated" or len(selected) != 1:
            raise Diagnostic("E_SCOPE", "/emit", "single successfully evaluated selection", report["status"])
        return report["freeze"]["programs"][selected[0]]
    if args.full:
        return report
    frozen, outcome = report["freeze"], report["evaluation"]
    summary = {k: frozen[k] for k in ("id", "stop", "spent", "remaining", "selected", "excluded",
                                      "ranking", "scores", "class_infeasibility")}
    summary["expansions"] = {row["revision"]["id"]: row["expansion"]["status"]
                             for row in frozen["checkpoint"]["records"] if row["expansion"]}
    if args.single_open:
        summary.update({key: report[key] for key in ("pin", "protocol", "independent_access")})
    if outcome:
        summary["held_out"] = {k: dict(status=r["status"], metrics=r.get("metrics"))
                               for k, r in outcome["results"].items()}
    return dict(summary, round=report["round"], replayed=report["replayed"], status=report["status"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("manifest", "freeze", "run", "evaluate", "replay", "audit"))
    parser.add_argument("--single-open", action="store_true", help="spend the round before reading held-out data")
    parser.add_argument("--expect", help="separately retained single-open selection pin")
    parser.add_argument("--round", help="Unique name within the host ledger")
    parser.add_argument("--db", help="Host SQLite ledger, default .tools/selection.sqlite")
    parser.add_argument("--policy", default=EXAMPLES/"evaluation.json")
    parser.add_argument("--problem", default="examples/two_machines.json")
    parser.add_argument("--contract", default="examples/analysis/b01.json")
    parser.add_argument("--analysis", default="examples/analysis/offline.json")
    parser.add_argument("--seed", default="examples/program/greedy.json")
    parser.add_argument("--data", action="append", help="Ordered training input")
    parser.add_argument("--patch", action="append", help="Ordered agent patch")
    parser.add_argument("--held-out", default=EXAMPLES/"holdout.json", help="Array, read only after freeze or by manifest")
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--full", action="store_true")
    output.add_argument("--emit-program", action="store_true", help="Export a unique selection on verified replay")
    args = parser.parse_args()
    if args.emit_program and args.action != "replay":
        parser.error("--emit-program requires replay")
    try:
        result = inspect(args)
    except Diagnostic as exc:
        result = dict(status="invalid", diagnostic=exc.record())
    except (sqlite3.Error, OSError, UnicodeError, RecursionError) as exc:
        result = dict(status="invalid", diagnostic=dict(code="E_INPUT", reason=str(exc)))
    print(json.dumps(result, ensure_ascii=True, indent=2))
    return int(result.get("status") not in (None, "frozen", "evaluated"))


if __name__ == "__main__":
    sys.exit(main())
