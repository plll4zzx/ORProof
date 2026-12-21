"""A JSON Lines host for typed ORProof edits. Each launch owns one revision graph."""
import argparse
from dataclasses import asdict
import json
from pathlib import Path
import sys

from core.agent import MAX_BYTES, SCHEMA, Workspace, public_diagnostic
from core.agent_worker import bind
from core.knowledge import Catalog
from core.math import Diagnostic
from core.wire import MODULE
from core.recheck import Review
from core.synthesis.inspection import score_space
from formal.incremental import Modules
from frontends.program_text import parse
from frontends.schedule_research import ScheduleResearch
from library import performance
from library.schedule_search import schedule_space

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT/"examples"


def create(args):
    if getattr(args,"gap",None) is not None:
        from frontends.gap_session import GapWorkspace
        if any((args.program,args.guards,args.data,args.problem,args.contract,args.analysis,args.catalog)):
            raise Diagnostic("E_SCOPE","/gap","one complete ratio host","conflicting host arguments")
        return GapWorkspace(MODULE.load(args.gap, "/gap"),state=args.state,expected=args.expect_state,
                            budget=args.gap_budget if args.gap_budget is not None else 64,
                            policy=args.gap_policy if args.gap_policy is not None else "ordered-v1",
                            writable=args.writable,revisions=args.revisions,
                            submissions=args.submissions,checks=args.checks)
    if any(getattr(args,k,None) is not None for k in ("gap_policy","gap_budget","expect_state")):
        raise Diagnostic("E_SCOPE","/gap","--gap host","missing")
    data = args.data if args.data else ([] if args.program else [EX/"analysis/bad_order.json"])
    spec = dict(problem=MODULE.load(args.problem or EX/"two_machines.json", "/problem"),
                contract=MODULE.load(args.contract or EX/"analysis/b01.json", "/contract"),
                analysis=MODULE.load(args.analysis or EX/"analysis/offline.json", "/analysis"),
                data=[MODULE.load(p, f"/data/{i}") for i,p in enumerate(data)])
    task, _ = bind(spec)
    if args.program:
        raw = (parse(MODULE.read(args.program, "/program"))[0]
               if args.program.suffix == ".orp" else MODULE.load(args.program, "/program"))
        space = score_space(task, raw, guards=args.guards)
        prover = Modules()
    else:
        if args.guards:
            raise Diagnostic("E_PERMISSION", "/guards", "explicit --program", None)
        space = schedule_space(task, MODULE.load(EX/"program/greedy.json", "/program"))
        prover = Modules(performance.generate, "ORProof.Performance")
    catalog = Catalog(MODULE.load(args.catalog or ROOT/"library/catalog.json", "/catalog"))
    rules = [asdict(e) for e in catalog.entries.values() if e.kind == "lemma"]
    review = Review(spec, prover)
    return Workspace(space, writable=args.writable, revisions=args.revisions,
                     submissions=args.submissions, rules=rules, state=args.state,
                     review=review, checks=args.checks,
                     analysis=None if args.program else ScheduleResearch(review))


def serve(workspace, stream, output):
    while True:
        line = stream.readline(MAX_BYTES+1)
        if not line:
            return
        if len(line) > MAX_BYTES and not line.endswith(b"\n"):
            # Drain this frame only, without treating a suffix as another command.
            while True:
                more = stream.readline(MAX_BYTES)
                if not more or more.endswith(b"\n"):
                    break
        print(json.dumps(workspace.handle(line), ensure_ascii=True, separators=(",", ":")),
              file=output, flush=True)


class AgentParser(argparse.ArgumentParser):
    def error(self, message):
        # argparse's default error may echo a filename or an entire private argument.
        self.exit(2, json.dumps(dict(status="invalid_host", diagnostic=dict(
            code="E_ARGUMENT", path="/arguments")))+"\n")


def main():
    parser = AgentParser(description=__doc__)
    parser.add_argument("--problem", type=Path)
    parser.add_argument("--contract", type=Path)
    parser.add_argument("--analysis", type=Path)
    parser.add_argument("--catalog", type=Path)
    parser.add_argument("--gap", type=Path, help="host a fixed ratio search plan")
    parser.add_argument("--gap-budget", type=int, help="total rule attempts in the ratio session")
    parser.add_argument("--gap-policy", help="host strategy version for ratio recovery")
    parser.add_argument("--expect-state", help="require the external checkpoint of this ratio journal")
    parser.add_argument("--program", type=Path, help="expose only main-program choice scores in an ORP or JSON program")
    parser.add_argument("--guards", action="store_true", help="also offer main-program choice guards for --program")
    parser.add_argument("--writable", nargs="*", help="allow only these slot names")
    parser.add_argument("--revisions", type=int, default=128)
    parser.add_argument("--submissions", type=int, default=512)
    parser.add_argument("--data", type=Path, action="append", help="host regression input, repeatable")
    parser.add_argument("--checks", type=int, default=64)
    parser.add_argument("--state", type=Path, help="persistent host SQLite journal")
    args = parser.parse_args()
    try:
        workspace = create(args)
    except (OSError, ValueError, RecursionError) as exc:
        error = public_diagnostic(exc) if isinstance(exc, Diagnostic) else dict(code="E_HOST", detail=type(exc).__name__)
        print(json.dumps(dict(schema=SCHEMA, status="invalid_host", diagnostic=error)))
        return 1
    serve(workspace, sys.stdin.buffer, sys.stdout)
    return 0


if __name__ == "__main__":
    sys.exit(main())
