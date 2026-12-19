"""Inspect, certify and concretize a program analysis model."""
import argparse
import json
from pathlib import Path
import sys

from core.math import Diagnostic, canonical, load
from core.program import lower
from formal.loops import check_generated
from formal.relaxation import verify as verify_bound
from frontends.analysis import inputs
from frontends.program_text import parse
from library.allocation.data import snapshot
from library.allocation.model import original
from library.allocation.prefix import prefix_bound
from library.concretize import SCHEMA as WITNESS, concretize, inspect_point, replay_witness
from library.performance import analysis_model, generate

REPORT = "orproof.analysis-bound-report.v1"
UNSAVED = object()


def _goals(model, graph, accepted):
    refs = {n["name"]: n["id"] for n in graph["nodes"]}
    obligations = dict(initial="initOK", definedness="checkedLoop", progress="existsRun",
                       termination="checkedLoop", membership="memberOK", exit_coverage="coverageOK",
                       feasibility="memberOK", reference_validity="referenceOK", quality="transferOK")
    result = []
    for goal in model.subject["side_goals"]:
        kind = goal["kind"]
        if kind in ("observation_permissions", "budget"):
            # The shape checker requires complete offline input and no resource limits.
            result.append(dict(goal, status="static_checked", computation=model.subject["computation"],
                               reason="whole_input" if kind == "observation_permissions" else "no_limits"))
        elif kind in obligations:
            result.append(dict(goal, status="proved" if accepted else "open",
                               theorem=obligations[kind], proof=refs[obligations[kind]]))
        else:
            result.append(goal)
    return result


def verify(program, task, saved=UNSAVED):
    if saved is not UNSAVED and type(saved) is not dict:
        raise Diagnostic("E_EVIDENCE", "/certificate", "branch certificate", saved)
    model = analysis_model(program, task, certificate=None if saved is UNSAVED else saved)
    cert = model.propose() if saved is UNSAVED else saved
    branches = model.check(cert)
    graph, source = generate(program, task, linear=cert)
    proof = check_generated(graph, source, "ORProof.Performance")
    accepted = proof["program_theorem"] == "proved"
    if accepted:
        proof["trust"]["membership"] = "total_solution_relation"
        proof["receipt"]["translations"]["membership"] = "proved"
    status = "proved" if accepted else "open"
    return dict(schema=REPORT, status="kernel_transfer_checked" if accepted else "incomplete",
                analysis=task.describe(), model=model.id, certificate=cert, branches=branches,
                coverage=status, domination=status, zero_reference=status, transfer=status,
                program_upper=canonical(task.guarantee.amount) if accepted else None,
                goals=_goals(model, graph, accepted), implementation="open", tightness="open", kernel=proof)


def inspect(args):
    saved = load(args.replay) if args.replay else UNSAVED
    if type(saved) is dict and saved.get("schema") == REPORT:
        saved = saved.get("certificate")
    if saved is not UNSAVED and type(saved) is not dict:
        raise Diagnostic("E_EVIDENCE", "/certificate", "object", saved)
    if args.allocation:
        if any((args.data, args.point, args.model, args.program, args.problem, args.contract,
                args.analysis, args.abstract_only)):
            raise Diagnostic("E_SCOPE", "/allocation", "snapshot inputs only", "mixed task")
        s = snapshot(load(args.allocation), args.case or "repair2")
        result = prefix_bound(s) if saved is UNSAVED else prefix_bound(s, saved)
        proof = verify_bound(original(s).instance, result["step"])
        return dict(result, schema=REPORT, status=proof["status"], kernel=proof)
    if args.case:
        raise Diagnostic("E_SCOPE", "/case", "allocation task", args.case)
    task, instances = inputs(args.problem or "examples/two_machines.json",
                             args.contract or "examples/analysis/b01.json",
                             args.analysis or "examples/analysis/offline.json",
                             [args.data] if args.data else [])
    raw, _ = parse(Path(args.program or "examples/program/move_first.orp").read_text(encoding="utf8"))
    program = lower(task.contract.problem, raw)
    instance = instances[0] if instances else None
    if args.point:
        point = load(args.point)
        if args.abstract_only:
            if instance is not None:
                raise Diagnostic("E_SCOPE", "/data", "no concrete input for abstract-only check", args.data)
            return inspect_point(analysis_model(program, task), point)
        result = concretize(program, task, point, instance=instance, paths=args.paths,
                            limit=args.limit, fuel=args.fuel)
        return dict(result, schema=REPORT)
    if args.abstract_only:
        raise Diagnostic("E_SCOPE", "/abstract-only", "point required", None)
    if saved is not UNSAVED and saved.get("schema") == WITNESS:
        return dict(replay_witness(program, task, saved, instance=instance, limit=args.limit, fuel=args.fuel),
                    schema=REPORT)
    if instance is not None:
        raise Diagnostic("E_SCOPE", "/data", "concretization only", "input for family theorem")
    if args.model:
        model = analysis_model(program, task)
        return dict(model.record(), id=model.id, status="declared", verified=False)
    return verify(program, task, saved)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("problem", "contract", "analysis", "program", "data", "allocation", "case"):
        parser.add_argument("--"+name)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--point")
    mode.add_argument("--replay")
    mode.add_argument("--model", action="store_true")
    parser.add_argument("--abstract-only", action="store_true")
    parser.add_argument("--paths", type=int, default=1000)
    parser.add_argument("--fuel", type=int, default=100000)
    parser.add_argument("--limit", type=int, default=100000)
    args = parser.parse_args()
    try:
        result = inspect(args)
    except Diagnostic as exc:
        result = dict(status="unknown" if exc.code == "E_BUDGET" else "invalid", diagnostic=exc.record())
    except (OSError, UnicodeError, RecursionError) as exc:
        result = dict(status="invalid", diagnostic=dict(code="E_INPUT", reason=str(exc)))
    print(json.dumps(result, ensure_ascii=True, indent=2))
    return int(result["status"] not in ("kernel_transfer_checked", "kernel_bound_checked", "declared", "realized"))


if __name__ == "__main__":
    sys.exit(main())
