"""Compile, execute, explore or replay an ORProof program under a host analysis task."""
import argparse
import json
from pathlib import Path
import sys

from core.math import Diagnostic, load
from core.program import SCHEMA, compare_prefixes, explore, lower, profile, replay, run
from .analysis import inputs
from .program_text import parse

TEXT = "orproof.program.text.v1"


def _location(path, spans):
    while path and path not in spans:
        path = path.rpartition("/")[0]
    if path in spans:
        line, column = spans[path]
        return dict(line=line, column=column)
    return None


def inspect(program, task, spans):
    subject = program.bind(task)
    blocks = []
    for proc in program.procedures:
        for pc, b in enumerate(proc.blocks):
            blocks.append(dict(procedure=proc.name, block=pc, instruction=b.key(),
                               path=b.path, source=_location(b.path, spans)))
    return dict(schema="orproof.program-report.v1", status="lowered", program=program.id,
                task=task.id, subject=subject.id, selector=subject.selector,
                blocks=blocks, input_reads=program.read_sets(), access_sites=program.access_sites(task),
                obligations=program.obligations(task), family="open")


def command(args, spans):
    task, instances = inputs(args.problem, args.contract, args.analysis, args.data)
    if args.dialect == TEXT:
        raw, positions = parse(Path(args.program).read_text(encoding="utf-8"))
        spans.update(positions)
    elif args.dialect == SCHEMA:
        raw = load(args.program)
    else:
        raise Diagnostic("E_SCHEMA", "/dialect", [TEXT, SCHEMA], args.dialect)
    program = lower(task.contract.problem, raw)
    if args.vector_goals:
        from formal.vector import definitions
        return dict(status="lowered", task=task.id, program=program.id,
                    target_source=definitions(program, task), program_theorem="open")
    if args.prove_loop or args.replay_proof:
        options = {}
        if args.replay_proof:
            saved = load(args.replay_proof)
            if type(saved) is dict and saved.get("schema") == "orproof.loop-report.v1":
                saved = saved.get("graph")
            options["saved"] = saved
        if args.reviewed_lemma:
            from formal.vector import verify
            return verify(program, task, args.reviewed_lemma, **options)
        from formal.loops import verify
        return verify(program, task, **options)
    if args.inspect:
        return inspect(program, task, spans)
    if not 0 <= args.on < len(instances):
        raise Diagnostic("E_INDEX", "/on", "input index within --data", args.on)
    instance = instances[args.on]
    if args.compare_prefix is not None:
        if args.arrived is not None or not 0 <= args.compare_prefix < len(instances):
            raise Diagnostic("E_PROTOCOL", "/compare-prefix", "second data index without --arrived", args.compare_prefix)
        return compare_prefixes(program, task, instance, instances[args.compare_prefix],
                                paths=args.paths, fuel=args.fuel, limit=args.limit)
    options = dict(fuel=args.fuel, limit=args.limit,
                   arrived=load(args.arrived) if args.arrived is not None else {})
    if args.replay:
        saved = load(args.replay)
        if type(saved) is dict and saved.get("schema") == "orproof.profile.v1":
            saved = saved.get("execution")
        return replay(program, task, instance, saved, **options)
    if args.profile:
        return profile(program, task, instance, **options)
    if args.explore:
        return explore(program, task, instance, paths=args.paths, **options)
    return run(program, task, instance, **options)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("problem", "contract", "analysis", "program"):
        parser.add_argument(name)
    parser.add_argument("--dialect", required=True, choices=(SCHEMA, TEXT))
    parser.add_argument("--data", action="append", default=[])
    parser.add_argument("--on", type=int, default=0)
    parser.add_argument("--arrived", help="Host snapshot of visible vector prefix lengths (JSON)")
    parser.add_argument("--fuel", type=int, default=100000, help="Host work per execution")
    parser.add_argument("--limit", type=int, default=100000, help="Original decision enumeration cap")
    parser.add_argument("--paths", type=int, default=1000, help="Maximum number of explored leaves")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--inspect", action="store_true")
    mode.add_argument("--prove-loop", action="store_true", help="Check a loop family in Lean")
    mode.add_argument("--vector-goals", action="store_true", help="Emit Lean goals for a vector choice loop")
    parser.add_argument("--reviewed-lemma", action="append", type=Path,
                        help="Run trusted local Lean library code for vector proofs, in order. Repeatable.")
    mode.add_argument("--replay-proof", help="Rebuild and recheck a saved loop graph or proof report")
    mode.add_argument("--compare-prefix", type=int, help="Compare common visible rounds with another --data index")
    mode.add_argument("--explore", action="store_true")
    mode.add_argument("--profile", action="store_true", help="Separate interpreter and exit check timings")
    mode.add_argument("--exit-only", action="store_true", help="Emit only a checked exit for frontends.contract")
    mode.add_argument("--replay", help="Saved single execution JSON")
    spans = {}
    try:
        args = parser.parse_args()
        if args.reviewed_lemma and not (args.prove_loop or args.replay_proof):
            parser.error("--reviewed-lemma requires --prove-loop or --replay-proof")
        result = command(args, spans)
        if args.exit_only and result["status"] in ("execution_checked", "partial_checked"):
            print(json.dumps(result["output"], ensure_ascii=True, indent=2))
            return 0
    except Diagnostic as exc:
        result = dict(status="blocked" if exc.code == "E_ENCODING" else "invalid", diagnostic=exc.record())
        if spans and exc.path.startswith(("/body", "/procedures")):
            result["source"] = _location(exc.path, spans)
    except (OSError, UnicodeError) as exc:
        result = dict(status="invalid", diagnostic=dict(code="E_FILE", reason=str(exc)))
    except RecursionError:
        result = dict(status="invalid", diagnostic=dict(code="E_DEPTH", reason="nesting limit"))
    print(json.dumps(result, ensure_ascii=True, indent=2))
    return int(result["status"] not in ("lowered", "execution_checked", "instance_checked", "partial_checked",
                                        "prefixes_checked", "kernel_loop_checked"))


if __name__ == "__main__":
    sys.exit(main())
