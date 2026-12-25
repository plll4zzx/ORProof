"""Check, run or prove a program. Use evaluate with optional --data for math v1. Use a fresh evidence directory for each revision."""
import argparse
import json
import sys
from pathlib import Path
from tempfile import mkdtemp

from .driver import ROOT, study, compare_shared
from .revisions import series


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    if argv[:1]==["cohort"]:
        from .cohort import main as cohort
        return cohort(argv[1:])
    if argv[:1]==["research"]:
        from .research import main as research
        return research(argv[1:])
    if argv[:1]==["sparse"]:
        from .sparse import main as sparse
        return sparse(argv[1:])
    if argv[:1]==["task"]:
        from frontends.task import main as task_main
        return task_main(argv[1:])
    p = argparse.ArgumentParser(prog="python -m orproof",description=__doc__,
        epilog="For research packets use python -m orproof research --help. For sparse LP/IP use python -m orproof sparse --help. For import-bound manifests use python -m orproof task --help.")
    p.add_argument("action",choices=("check","run","prove","lemmas","evaluate"))
    p.add_argument("--program",type=Path,required=True,help=".orp source or v1 .json")
    p.add_argument("--task",type=Path,help="fixed integer task")
    p.add_argument("--problem",type=Path,help="standard problem declaration")
    p.add_argument("--contract",type=Path)
    p.add_argument("--analysis",type=Path)
    p.add_argument("--data",type=Path,help="one instance of a standard problem")
    p.add_argument("--reviewed-lemma",action="append",type=Path,default=[],
                   help="trusted local Lean library for a vector family proof")
    p.add_argument("--solver",type=Path,help="trusted local executable accepting integer request JSON (default Z3)")
    p.add_argument("--timeout-ms",type=int,default=10000,help="wall time per integer request including startup")
    p.add_argument("--request-limit",type=int,default=64,help="maximum distinct integer requests")
    p.add_argument("--fuel",type=int,default=100000)
    p.add_argument("--limit",type=int,default=1,help="enumeration limit for the interpreter's exit check")
    p.add_argument("--compare-depth",type=int,choices=range(1,33),metavar="1..32",
                   help="also compare bounded call expansion (fixed tasks only)")
    p.add_argument("--revision",action="append",type=Path,default=[],
                   help="next .orp entry in the same process (repeat in order)")
    p.add_argument("--previous",type=Path,help="prior evidence directory for revision comparison")
    p.add_argument("--shared-policy",choices=("isolate","batch","cold","compare"),default="isolate",
                   help="retry independent shared branches, keep the batch intact, recheck from scratch, or compare all three")
    p.add_argument("--replay",type=Path,help="rebuild and compare an earlier receipt for this action")
    p.add_argument("--output",type=Path,help="new directory under .tools or outside the checkout")
    a = p.parse_args(argv)
    parts = (a.problem,a.contract,a.analysis)
    standard = None
    if a.action in ("lemmas","evaluate"):
        if a.task or any(parts) or (a.data and a.action!="evaluate"):
            p.error(a.action+" checks the declarations in --program alone")
    elif a.task:
        if any(parts) or a.data:
            p.error("choose either --task or standard declarations")
    elif all(parts):
        if a.action=="run" and not a.data:
            p.error("run requires --data for a standard problem")
        standard = (*parts,[a.data] if a.data else [])
    else:
        p.error("provide --task or --problem, --contract and --analysis")
    if a.reviewed_lemma and not (standard and a.action=="prove"):
        p.error("--reviewed-lemma requires a standard family proof")
    if a.compare_depth and not (a.task and a.action in ("run","prove")):
        p.error("--compare-depth requires run or prove with --task")
    if a.revision:
        if a.action not in ("lemmas","prove") or any(p.suffix!=".orp" for p in [a.program,*a.revision]):
            p.error("revision series require .orp files and lemmas or prove")
    elif a.shared_policy!="isolate" and (not a.previous or a.action not in ("prove","lemmas")):
        p.error("--shared-policy requires --previous and prove or lemmas")
    if not a.revision and a.shared_policy=="compare" and a.replay:
        p.error("replay individual policies separately")
    if min(a.fuel,a.limit)<1:
        p.error("budgets must be positive")
    try:
        out = a.output
        if out is None:
            (ROOT/".tools").mkdir(exist_ok=True)
            out = Path(mkdtemp(dir=ROOT/".tools",prefix="orproof-"))/"evidence"
        if ROOT in out.resolve().parents and ROOT/".tools" not in out.resolve().parents:
            p.error("use .tools or a directory outside the protected checkout")
        run = compare_shared if a.shared_policy=="compare" else study
        if a.revision:
            run = series
        report = run(a.task.read_bytes() if a.task else None,a.program.read_bytes().decode("utf8"),
                       out,a.compare_depth,action=a.action,standard=standard,fuel=a.fuel,limit=a.limit,
                       previous=a.previous,shared_policy=a.shared_policy,receipt=a.replay,reviewed=a.reviewed_lemma,
                       entry=a.program,structured=a.program.suffix==".json",solver=a.solver,timeout_ms=a.timeout_ms,request_limit=a.request_limit,
                       **(dict(revisions=a.revision) if a.revision else
                          dict(data_path=a.data) if a.action=="evaluate" else {}))
    except (OSError,ValueError,UnicodeError) as exc:
        print(json.dumps(dict(status="open",reason=str(exc))))
        return 2
    summary = {k:report[k] for k in ("status","revision","task","point","objective","output",
                "exit_status","family","changed","issue") if k in report}
    print(json.dumps(dict(summary,directory=str(out)),ensure_ascii=False))
    return 2 if report["status"]=="open" else 0


if __name__=="__main__":
    raise SystemExit(main())
