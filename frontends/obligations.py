"""Review a sequence of program drafts against one immutable analysis task."""
import argparse
import json
from pathlib import Path
from subprocess import TimeoutExpired

from core.agent_worker import _case, bind
from core.math import Diagnostic, identity, load
from core.program.draft import compile_draft
from formal.obligations import Prover
from .program_text import parse


_UNSAVED = object()
DEFAULT_FUEL = 1000


def _changes(old, new):
    def sites(proof):
        return {identity("program.site", [n["kind"], n["path"], n["route"]]): n
                for n in proof.get("goals", [])}

    a, b = sites(old), sites(new)
    rows = []
    for site in sorted(a.keys() | b.keys()):
        left, right = a.get(site), b.get(site)
        n = right or left
        if not left:
            reason = "added"
        elif not right:
            reason = "removed"
        elif left["key"] != right["key"]:
            reason = "changed"
        elif left["status"] == right["status"] == "proved":
            reason = "retained"
        else:
            reason = "unresolved"
        rows.append(dict(site=site, kind=n["kind"], path=n["path"], route=n["route"],
                         change=reason, before=left and left["key"], after=right and right["key"]))
    return rows


def _inspect(prover, task, cases, data, program, limits, cold):
    try:
        proof = prover.check(program, task, cold=cold)
    except Diagnostic as exc:
        if exc.code != "E_ENCODING":
            raise
        # Access and structural obligations remain visible for unsupported programs.
        return dict(status="open", diagnostic=exc.record(), structural=program.obligations(task),
                    goals=[], cases=[])
    rows = []
    if not any(n["kind"] == "selector" and n["status"] == "blocked" for n in proof["goals"]):
        for case, raw in zip(cases, data):
            row = _case(task, program, case, raw, limits)
            if proof["status"] == "proved" and row["status"] in ("counterexample", "execution_error", "blocked"):
                raise Diagnostic("E_CONFLICT", "/cases", "execution consistent with checked theorem", row)
            rows.append(row)
    return dict(**proof, cases=rows)


def _bindings(program, source, task):
    # Names for the generated Lean projections and the draft's internal slots.
    fields = [dict(name=d.name, kind=d.kind, projection=f"p.i{i}")
              for i,d in enumerate(task.contract.problem.params)]
    slots = []
    proc = program.procedures[0]
    for i, (slot, kind, writable) in enumerate(proc.layout):
        block = proc.blocks[i]
        slots.append(dict(slot=slot, name=source["body"][i][1], path=block.path, kind=kind,
                          writable=writable, projection=f"s.v{i}"))
    return dict(inputs=fields, locals=slots)


def review(spec, sources, *, audit=False, replay=_UNSAVED, fuel=DEFAULT_FUEL):
    if type(fuel) is not int or fuel <= 0:
        raise Diagnostic("E_BUDGET", "/fuel", "positive host execution budget", fuel)
    limits = dict(paths=64, fuel=fuel, limit=1000)
    if not sources:
        raise Diagnostic("E_INPUT", "/program", "at least one program", sources)
    if type(spec.get("data")) is not list:
        raise Diagnostic("E_TYPE", "/data", "array of regression inputs", spec.get("data"))
    task, cases = bind(spec)
    engine = Prover()
    revisions = []
    for raw in sources:
        source, spans = parse(raw) if isinstance(raw, str) else (raw, {})
        program = compile_draft(task.contract.problem, source)
        row = _inspect(engine, task, cases, spec["data"], program, limits, False)
        work = row.pop("work", None)
        if audit:
            fresh = _inspect(Prover(), task, cases, spec["data"], program, limits, True)
            fresh.pop("work", None)
            if identity("paths.result", fresh) != identity("paths.result", row):
                raise Diagnostic("E_CONFLICT", "/audit", "cold reconstruction", program.id)
        previous = revisions[-1] if revisions else {}
        changes = _changes(previous, row)
        revisions.append(dict(**row, program=program.id, source=identity("program.source", raw),
                              spans={p or "/":list(pos) for p,pos in spans.items()},
                              bindings=_bindings(program, source, task) if row["goals"] else None,
                              visibility=program.access_sites(task), changes=changes, work=work,
                              from_base=_changes(revisions[0], row) if revisions else []))
    report = dict(schema="orproof.program-review.v1", task=task.id, limits=limits,
                  inputs=spec["data"], cold_checked=audit, revisions=revisions,
                  status="proved" if all(r["status"] == "proved" for r in revisions) else "open")
    report["id"] = identity("program.review", report)
    if replay is not _UNSAVED and identity("archive", report) != identity("archive", replay):
        raise Diagnostic("E_REPLAY", "/replay", "identical reconstructed review", "mismatch")
    return report


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", type=Path)
    for name in ("contract", "analysis", "data"):
        parser.add_argument("--"+name, type=Path, required=True)
    parser.add_argument("--program", type=Path, required=True, nargs="+")
    parser.add_argument("--fuel", type=int, default=DEFAULT_FUEL, help="host work per execution")
    parser.add_argument("--audit", action="store_true", help="compare with cold Lean and runtime checks")
    parser.add_argument("--replay", type=Path, help="reconstruct and compare an entire saved review")
    args = parser.parse_args(argv)
    try:
        spec = {k:load(getattr(args,k)) for k in ("problem","contract","analysis","data")}
        sources = [p.read_text(encoding="utf8") if p.suffix == ".orp" else load(p) for p in args.program]
        report = review(spec, sources, audit=args.audit, fuel=args.fuel,
                        replay=load(args.replay) if args.replay else _UNSAVED)
    except Diagnostic as exc:
        print(json.dumps(dict(status="rejected", diagnostic=exc.record())))
        return 1
    except TimeoutExpired:
        print(json.dumps(dict(status="unknown", reason="backend_timeout")))
        return 2
    except (OSError, ValueError, RuntimeError):
        print(json.dumps(dict(status="unknown", reason="review_unavailable")))
        return 2
    print(json.dumps(report, sort_keys=True))
    return 0 if report["status"] == "proved" else 2


if __name__ == "__main__":
    raise SystemExit(main())
