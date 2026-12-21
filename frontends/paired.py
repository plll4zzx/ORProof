"""Register programs and a budget, then bind a panel and perform one paired evaluation."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sqlite3

from core.analysis import declare_analysis
from core.contracts import declare_contract
from core.math import Diagnostic, identity
from core.problem import declare
from core.program import lower
from core.synthesis.contacts import GENESIS, ScreenedComparison, ScreenedRound
from core.synthesis.metered import MeteredComparison
from core.synthesis.timed import TimedComparison, TimedRound
from core.synthesis.paired import Comparison, PairedRound, RESULT, require
from core.synthesis.queue import FRESH
from core.wire import MODULE
from frontends.program_text import parse


def comparison(args):
    problem = declare(MODULE.load(args.problem, "/problem"))
    contract = declare_contract(problem, MODULE.load(args.contract, "/contract"))
    task = declare_analysis(contract, MODULE.load(args.analysis, "/analysis"))
    arms = []
    for label, path in args.arm:
        text = MODULE.read(path, "/program").replace("\r\n", "\n")
        spec = MODULE.parse(text, "/program") if text.lstrip().startswith("{") else parse(text)[0]
        arms.append((label, sha256(text.encode()).hexdigest(), lower(problem, spec)))
    policy = MODULE.load(args.policy, "/policy")
    training = FRESH
    if args.training is not None:
        require(args.history is not None, "E_SCOPE", "/training")
        training = MODULE.load(args.training, "/training")
    if args.slot_ms is not None:
        require(args.history is not None, "E_SCOPE", "/history")
        history = GENESIS if args.history == "initial" else args.history
        return TimedComparison(args.round, task, arms, policy, args.calls, history, args.slot_ms,
                               training=training)
    if args.history is not None:
        return ScreenedComparison(args.round, task, arms, policy, args.calls,
                                  GENESIS if args.history == "initial" else args.history, training=training)
    if args.calls is not None:
        return MeteredComparison(args.round, task, arms, policy, args.calls)
    return Comparison(args.round, task, arms, policy)


def inspect(args):
    action = args.action
    require((args.head is not None) == (args.history is not None and action not in ("freeze", "assign")),
            "E_SCOPE", "/head")
    for name, needed in (("expect", action != "freeze"), ("panel", action != "freeze"),
                         ("db", action != "freeze"), ("inputs", action == "evaluate"),
                         ("result", action == "replay")):
        require((getattr(args, name) is not None) == needed, "E_SCOPE", "/"+name)
    plan = comparison(args)
    total = len(plan.arms)*plan.policy["size"]
    info = dict(registration=plan.pin, total=total, population=plan.policy["population"],
                acceptance="open", independent_access="unverified")
    if "allocation" in plan.plan:
        info.update(allocation=plan.plan["allocation"])
    if action == "freeze":
        return dict(info, status="registered", plan=plan.plan)
    if action == "assign":
        require(args.expect == plan.pin, "E_EVIDENCE", "/plan")
    experiment = plan.assign(MODULE.load(args.panel, "/panel"), expected=plan.pin)
    info["declared_overlap"] = experiment.overlap
    screened = TimedRound if args.slot_ms is not None else ScreenedRound
    session = (PairedRound(args.db, args.round, experiment) if args.history is None else
               screened(args.db, args.round, experiment, head=args.head))
    if action == "assign":
        report = session.start()
        if args.history is not None:
            info["head"] = report["history"]
        return dict(info, status=report["status"], pin=report["pin"])
    if action == "audit":
        audit = session.audit(expected=args.expect)
        return dict(info, status="audited", audit=audit,
                    unresolved=total if audit["stage"] != "closed" else None)
    if action == "evaluate":
        report = session.evaluate(lambda: MODULE.load(args.inputs, "/inputs"), expected=args.expect)
    elif args.slot_ms is not None:
        report = session.replay(expected=args.expect, result_pin=args.result)
    else:
        report = session.replay(expected=args.expect)
    result = report["evaluation"]
    require(result is not None, "E_ROUND", "/evaluation")
    digest = identity(RESULT, result)
    if action == "replay":
        require(digest == args.result, "E_EVIDENCE", "/result")
    if "work" in result:
        info.update(work=result["work"])
    reasons = {}
    for row in result["rows"]:
        for cell in row.values():
            for key, n in cell["reasons"].items():
                reasons[key] = reasons.get(key, 0) + n
    return dict(info, status=result["status"], result=digest, pin=report["pin"],
                summary=result["summary"], path_reasons=reasons, replayed=report["replayed"])


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=("freeze", "assign", "evaluate", "replay", "audit"))
    for key in ("problem", "contract", "analysis", "policy", "round"):
        p.add_argument("--"+key, required=True)
    p.add_argument("--arm", nargs=2, action="append", required=True, metavar=("LABEL", "PROGRAM"),
                   help="first program is the baseline")
    for key in ("db", "panel", "inputs"):
        p.add_argument("--"+key, type=Path)
    p.add_argument("--expect", help="registration for assign, panel pin for evaluate, replay or audit")
    p.add_argument("--calls", type=int, help="interpreter entries per instance and arm, including replay")
    p.add_argument("--slot-ms", type=int, help="soft per-slot deadline checked after each interpreter call")
    p.add_argument("--history", help="pre-registration exposure head or initial, requires a metered plan")
    p.add_argument("--training", type=Path, help="known inputs in policy.seen order for screened comparisons")
    p.add_argument("--head", help="independently retained current exposure head")
    p.add_argument("--result", help="independently held outcome digest for replay")
    args = p.parse_args(argv)
    try:
        result = inspect(args)
    except (Diagnostic, sqlite3.Error, OSError, RecursionError, UnicodeError, KeyError, TypeError) as exc:
        result = dict(status="rejected", code=exc.code if isinstance(exc, Diagnostic) else "E_INPUT")
    print(json.dumps(result, indent=2))
    return int(result["status"] in ("rejected", "incomplete"))


if __name__ == "__main__":
    raise SystemExit(main())
