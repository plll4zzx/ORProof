"""Search and replay alternative proofs of one weighted vertex cover guarantee."""
import argparse
import json
from pathlib import Path
import sys

from core.math import Diagnostic, load
from core.synthesis.research import replay
from library.cover_research import search

EXAMPLES = Path(__file__).resolve().parents[1] / "examples" / "research"


def inspect(args):
    data = load(args.problem)
    goal_path = getattr(args, "goal", None)
    goal = load(goal_path) if goal_path is not None else None
    absent = getattr(args, "withdraw_entry", ())
    if goal_path is not None:
        if type(goal) is not dict or args.proposals or args.resume:
            raise Diagnostic("E_SCOPE", "/goal", "fresh discovery or same-budget replay", "invalid")
    elif absent:
        raise Diagnostic("E_SCOPE", "/withdraw-entry", "goal-directed discovery", "missing goal")
    else:
        routes = load(args.proposals or EXAMPLES / "routes.json")

    def run(limit):
        if goal is not None:
            from library.cover_discovery import discover
            return discover(data, goal, budget=limit, withdraw=args.withdraw, absent=absent)
        return search(data, routes, budget=limit, withdraw=args.withdraw,
                      origin="agent" if args.proposals else "human")

    if args.resume:
        previous = load(args.resume)
        old = previous.get("budget") if type(previous) is dict else None
        if type(old) is not int or not 0 <= old < args.budget:
            raise Diagnostic("E_BUDGET", "/resume", "smaller nonnegative prefix budget", old)
        replay(previous, run(old))
    report = run(args.budget)
    if args.replay:
        replay(load(args.replay), report)
    if args.save:
        with Path(args.save).open("x", encoding="utf8") as out:
            json.dump(report, out, ensure_ascii=True, indent=2)
    if args.full:
        return report
    paths = {}
    for name in report["goals"]["original"]["alternatives"]:
        node = report["nodes"][name]
        if name.startswith("missing/"):
            continue
        evidence = node.get("evidence", {})
        paths[name] = dict(status=node["status"], answer=evidence.get("answer"), cost=evidence.get("cost"),
                           theorem=evidence.get("kernel", {}).get("target_sha256"))
    origins = {}
    for name, p in report["proposals"].items():
        origins.setdefault(p["origin"], []).append(name)
    checked = [p for p in report["attempts"] if report["nodes"]["apply/" + p]["status"] == "proved"]
    return dict(status=report["status"], scope="instance", revision=report["revision"], spent=report["spent"],
                **({"discovery": report["discovery"]} if goal is not None else {}),
                frontier=report["frontier"], selected=report["goals"]["original"]["selected"],
                paths=paths, origins=origins, checked=checked, replayed=bool(args.replay or args.resume))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--problem", default=EXAMPLES / "triangle.json")
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--proposals", help="Agent-supplied routes, replacing the human fixture")
    source.add_argument("--goal", help="Discover methods from the guarantee and available edits")
    parser.add_argument("--withdraw-entry", action="append", default=[], help="Withdraw a catalog version")
    parser.add_argument("--budget", type=int, default=64)
    parser.add_argument("--withdraw", action="append", default=[], help="Disable a named proposal")
    parser.add_argument("--save", help="Write a new full JSON archive, refusing to overwrite")
    parser.add_argument("--full", action="store_true")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--replay", help="Rebuild and compare the entire archive")
    mode.add_argument("--resume", help="Verify a prefix before searching with a larger total budget")
    try:
        report = inspect(parser.parse_args())
    except Diagnostic as exc:
        report = dict(status="invalid", diagnostic=exc.record())
    except (OSError, UnicodeError, RecursionError) as exc:
        report = dict(status="invalid", diagnostic=dict(code="E_INPUT", reason=str(exc)))
    print(json.dumps(report, ensure_ascii=True, indent=2))
    return int(report["status"] != "proved")


if __name__ == "__main__":
    sys.exit(main())
