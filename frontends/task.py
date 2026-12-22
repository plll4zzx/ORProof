"""Compile a frozen task, apply authorized changes, execute and cold-replay the revision."""
import argparse
from dataclasses import replace
import json
from pathlib import Path, PurePosixPath
import re
from subprocess import TimeoutExpired

from core.dependencies import compare_graphs, compare_local
from core.knowledge import Catalog
from core.math import Diagnostic, fields, identity
from core.wire import MODULE, REPORT as REPORT_LIMITS
from core.program import run
from core.replay_diff import ReplayMismatch
from core.semantics import TranslationMismatch
from core.revision import SCHEMA, assemble, require
from formal import kernel
from frontends.program_text import parse

REPORT = "orproof.task-report.v1"
ROLES = ("problem", "instance", "contract", "analysis", "program", "library")
_STRUCTURE = frozenset(ROLES) | frozenset("""
    imports schema editable units transforms changes change target trace inspect transfer
    candidate map replay run report compiled task_ref revision_ref history execution proof
    task base patch edits node expression body procedures path sha256 parameters decisions
    assumptions constraints direction objective guarantees reference columns order rows domains bound
    scenarios coverage clauses rules limits arguments quantifier source point coefficients
""".split())


class _Parser(argparse.ArgumentParser):
    def error(self, message):
        self.exit(2, json.dumps(dict(status="rejected", diagnostic=dict(
            code="E_ARGUMENT", path="/arguments", redacted=True)))+"\n")


def _public_path(exc):
    # An unknown field may itself be sensitive. Never retain that key, even when
    # its spelling happens to be another valid structural name.
    parts = exc.path.split("/")[1:]
    if exc.code in ("E_UNKNOWN", "E_DUPLICATE"):
        parts = parts[:-1]
    safe = []
    for part in parts:
        if part not in _STRUCTURE and not re.fullmatch(r"0|[1-9][0-9]{0,5}", part):
            break
        safe.append(part)
    return "/"+"/".join(safe)


def _module_name(role, ref):
    loc = "/imports/"+role
    fields(ref, loc, ("path", "sha256"))
    name = ref["path"]
    require(type(name) is str and re.fullmatch(r"[A-Za-z0-9_./-]+", name) and
            not PurePosixPath(name).is_absolute() and all(x not in ("", ".", "..") for x in name.split("/")),
            "E_SCOPE", loc+"/path", "relative module inside source root", name)
    return name


def _checked_text(role, ref, raw):
    loc = "/imports/"+role
    require(type(raw) is str, "E_TYPE", loc, "UTF-8 source", "invalid")
    text = MODULE.text(raw.encode("utf8"), loc).replace("\r\n", "\n")
    require(kernel.digest(text) == ref["sha256"], "E_VERSION", loc+"/sha256", ref["sha256"], "different")
    return text


def source(root, role, ref, *, original=False):
    loc = "/imports/"+role
    name = _module_name(role, ref)
    path = root.joinpath(*name.split("/")).resolve()
    require(path.is_relative_to(root) and path.is_file(), "E_SCOPE", loc, "regular local file", name)
    raw = MODULE.read(path, loc)
    text = _checked_text(role, ref, raw)
    return raw if original else text


def compile_task(root, manifest, *, documents=None):
    """Compile either local files or a complete in-memory snapshot, never a mixture."""
    MODULE.encode(manifest, "/task")
    fields(manifest, "", ("schema", "imports", "editable", "units", "transforms"))
    require(manifest["schema"] == SCHEMA, "E_SCHEMA", "/schema", SCHEMA, manifest["schema"])
    fields(manifest["imports"], "/imports", ROLES)
    if documents is None:
        sources = {role: source(Path(root).resolve(), role, manifest["imports"][role]) for role in ROLES}
    else:
        require(root is None, "E_SCOPE", "/imports", "no filesystem fallback", "mixed sources")
        fields(documents, "/documents", ROLES)
        sources = {}
        for role in ROLES:
            ref = manifest["imports"][role]
            _module_name(role, ref)
            sources[role] = _checked_text(role, ref, documents[role])
    modules, spans = {}, {}
    for role, text in sources.items():
        if role == "program" and not text.lstrip().startswith("{"):
            try:
                modules[role], spans = parse(text)
            except Diagnostic as exc:
                raise Diagnostic(exc.code, "/imports/"+role+exc.path, exc.expected, exc.actual) from exc
        else:
            modules[role] = MODULE.parse(text, "/imports/"+role)
    projection = None
    chain = manifest["transforms"]
    if chain != []:
        from core.fixed_binding import bind
        from library.allocation import projection as two_periods
        adapters = {two_periods.SCHEMA: two_periods}
        require(type(chain) is list and len(chain) == 1 and type(chain[0]) is dict
                and type(chain[0].get("schema")) is str and chain[0]["schema"] in adapters,
                "E_CAPABILITY", "/transforms", "registered projection", "unverified chain")
        projection = bind(manifest, modules, sources, adapters[chain[0]["schema"]])
    return assemble(manifest, modules, spans, projection=projection,
                    documents=tuple((k, sources[k]) for k in ("problem", "instance", "contract")))


def match(expected, actual, path, *, compiled=None):
    if identity(REPORT, expected) != identity(REPORT, actual):
        raise ReplayMismatch(path, expected, actual, compiled)


def check_changes(changes):
    require(type(changes) is list and len(changes) <= 32, "E_BUDGET", "/changes", "up to 32 edits", "invalid")
    # Embedded edits must pass the same budget as a standalone changes file.
    MODULE.encode(changes, "/changes")


def execute(root, manifest, changes, *, saved=None, prove=False, work=None, cold=False, trace=False,
            withdrawn=(), documents=None, array_facts=False):
    check_changes(changes)
    if saved is not None:
        REPORT_LIMITS.encode(saved, "/report")
    current = compile_task(root, manifest, documents=documents)

    def imported(role):
        ref = manifest["imports"][role]
        if documents is not None:
            return _checked_text(role, ref, documents[role])
        return source(Path(root).resolve(), role, ref)
    if withdrawn:
        require(type(withdrawn) in (tuple, list) and all(type(k) is str and k for k in withdrawn)
                and len(withdrawn) == len(set(withdrawn)) and not current.projection and prove
                and type(saved) is dict and type(saved.get("proof")) is dict,
                "E_SCOPE", "/imports/library", "direct proved replay and unique withdrawals", "invalid")
        text = imported("library")
        catalog = Catalog(MODULE.parse(text, "/imports/library"), withdrawn=withdrawn)
        current = replace(current, catalog=catalog)
    if saved is not None:
        fields(saved, "/report", ("schema", "compiled", "changes", "history", "execution", "proof"))
        match(REPORT, saved["schema"], "/schema")
        match(current.task_ref, saved["compiled"].get("task_ref") if type(saved["compiled"]) is dict else None,
              "/compiled/task_ref")
    if saved is not None and type(saved["proof"]) is dict:
        proof = saved["proof"]
        if "structured_trace" in proof or ("queue" in proof and not changes):
            trace = True
    trace_text = None
    if trace:
        require(not changes and not current.projection, "E_CAPABILITY", "/trace",
                "unmodified direct program", "revision or projection")
        trace_text = imported("program")
        prove = True
    history, revisions = [], [current]
    require(not array_facts or (prove and not current.projection), "E_SCOPE", "/local",
            "direct task with proof", "incompatible mode")
    for change in changes:
        prev = current.index()
        current = current.revise(change)
        revisions.append(current)
        following = current.index()
        before, after = set(prev["goal_refs"]), set(following["goal_refs"])
        history.append(dict(parent=prev["revision_ref"], revision=current.id,
                            invalidated=sorted(before-after), introduced=sorted(after-before),
                            dependencies=compare_graphs(prev["dependencies"], following["dependencies"]),
                            unchanged=sorted(before & after)))
    compiled = current.index()
    if saved is not None:
        match(compiled, saved["compiled"], "/compiled", compiled=compiled)
    task = current.analysis
    require(not task.computation.oracles, "E_CAPABILITY", "/analysis/oracles", "local computation", "external")
    # Re-execute the selector from the source. Actions in the report are not hints.
    if prove:
        from formal.revision import verifier
        verify = verifier(cold=cold or saved is not None, work=work, trace_text=trace_text,
                          array_facts=array_facts)
    prior = None
    for i, step in enumerate(revisions):
        execution = run(step.revision.program, task, step.instance)
        if step.projection:
            execution["projection"] = step.projection.validate(execution)
        proof = None
        if prove:
            if step.projection:
                from formal.fixed_binding import certify
                proof = certify(step, execution, verify)
            else:
                proof = verify(step, execution)
        if i:
            history[i-1].update(prior_exit=prior, same_instance_claim=bool(
                proof and prior and proof["module"] == prior["module"] and proof["point"] == prior["point"]))
            if proof and prior and "local" in proof and "local" in prior:
                history[i-1]["local"] = compare_local(prior["local"], proof["local"])
        prior = proof
    if saved is not None:
        match(history, saved["history"], "/history")
        match(execution, saved["execution"], "/execution", compiled=compiled)
    report = dict(schema=REPORT, compiled=compiled, changes=changes, history=history,
                  execution=execution, proof=proof)
    if saved is not None:
        match(proof, saved["proof"], "/proof", compiled=compiled)
        match(report, saved, "/report")
    return report


def main(argv=None):
    parser = _Parser(description=__doc__)
    parser.add_argument("op", choices=("compile", "domains", "run", "replay", "transfer", "inspect"))
    parser.add_argument("task", type=Path, help="host-supplied declaration")
    parser.add_argument("--root", type=Path, default=Path.cwd(), help="host-supplied import directory")
    parser.add_argument("--changes", type=Path, help="ordered, parent-bound changes")
    parser.add_argument("--report", type=Path)
    parser.add_argument("--expect", help="independently retained report or domain digest")
    parser.add_argument("--withdraw", action="append", default=[], help="replay with this library version disabled")
    parser.add_argument("--prove", action="store_true", help="require a Lean instance proof")
    parser.add_argument("--array-facts", action="store_true", help="try guarded array invariants in local proofs")
    parser.add_argument("--require-trace-proof", action="store_true",
                        help="require Lean replay of a supported program's events and answer")
    parser.add_argument("--target", type=Path, help="target declaration for finite transfer")
    parser.add_argument("--map", type=Path, help="column permutation for finite transfer")
    parser.add_argument("--candidate", type=Path, help="finite witness for semantic inspection")
    args = parser.parse_args(argv)
    try:
        require(not args.array_facts or args.op in ("run","replay"), "E_SCOPE", "/local",
                "run or replay", args.op)
        require(not args.withdraw or args.op == "replay", "E_SCOPE", "/imports/library",
                "host withdrawals on proof replay", args.op)
        require(not args.require_trace_proof or args.op in ("run","replay"),
                "E_SCOPE", "/trace", "run or replay", args.op)
        manifest = MODULE.load(args.task, "/task")
        if args.op == "inspect":
            from core.analysis.scopes import inspect_scope
            require(not (args.changes or args.report or args.expect or args.prove or args.map or args.target),
                    "E_CAPABILITY", "/inspect", "semantic inspection only", "execution or proof requested")
            candidate = MODULE.load(args.candidate, "/candidate") if args.candidate else None
            require(not args.candidate or type(candidate) is dict, "E_TYPE", "/candidate", "object", "invalid")
            print(json.dumps(inspect_scope(manifest, candidate)))
            return 0
        require(not args.candidate, "E_SCOPE", "/candidate", "inspect only", args.op)
        if args.op != "transfer":
            require(not (args.map or args.target), "E_SCOPE", "/map", "transfer command", args.op)
        if args.op == "transfer":
            from core.transforms.permutation import check
            require(args.map and args.target and not (args.changes or args.report or args.expect or args.prove),
                    "E_SCOPE", "/transfer", "source, target and mapping", "invalid arguments")
            mapping = MODULE.load(args.map, "/map")
            target = MODULE.load(args.target, "/target")
            before = compile_task(args.root, manifest)
            after = compile_task(args.root, target)
            require(not (before.projection or after.projection), "E_CAPABILITY", "/transfer",
                    "direct models only", "projection")
            row = execute(args.root, manifest, [])["execution"]
            require(row.get("output", {}).get("kind") == "solution", "E_EVIDENCE",
                    "/transfer", "source solution", row["status"])
            result = check(before, after, mapping, row["output"]["point"])
        elif args.op == "domains":
            from core.problem.definedness import audit
            require(not (args.report or args.prove), "E_SCOPE", "/domains",
                    "finite model domain check", "unexpected option")
            changes = MODULE.load(args.changes, "/changes") if args.changes else []
            check_changes(changes)
            current = compile_task(args.root, manifest)
            for change in changes:
                current = current.revise(change)
            result = audit(current)
            if args.expect is not None:
                match(args.expect, result["digest"], "/report")
            REPORT_LIMITS.encode(result, "/report")
        elif args.op == "compile":
            require(not (args.changes or args.report or args.expect or args.prove), "E_SCOPE", "/compile",
                    "task only", "unexpected option")
            result = compile_task(args.root, manifest).index()
        else:
            saved = None
            if args.op == "replay":
                require(args.report and args.expect and not args.changes,
                        "E_SCOPE", "/replay", "report and independent digest", "invalid arguments")
                saved = REPORT_LIMITS.load(args.report, "/report")
                require(type(saved) is dict and identity(REPORT, saved) == args.expect,
                        "E_EVIDENCE", "/report", "pinned report", "different")
                changes = saved.get("changes")
            else:
                require(args.expect is None, "E_SCOPE", "/run", "no prior digest", "unexpected")
                changes = MODULE.load(args.changes, "/changes") if args.changes else []
            work = []
            report = execute(args.root, manifest, changes, saved=saved, work=work, trace=args.require_trace_proof,
                             withdrawn=args.withdraw, array_facts=args.array_facts,
                             prove=args.prove or saved is not None and saved.get("proof") is not None)
            if saved is None and args.report:
                payload = REPORT_LIMITS.encode(report, "/report", newline=True)
                with args.report.open("xb") as handle:
                    handle.write(payload)
            row = report["execution"]
            result = dict(status="replayed" if saved else "recorded", digest=identity(REPORT, report),
                          task=report["compiled"]["task_ref"], revision=report["compiled"]["revision_ref"],
                          execution=row["status"], output=row.get("output"), exit=row.get("exit"),
                          proof=report["proof"], family="open", local_work=work)
            if "projection" in row:
                result["projection"] = row["projection"]
            if args.withdraw:
                result["withdrawal_check"] = dict(report=args.expect, withdrawn=sorted(args.withdraw))
                result["withdrawal_check"]["id"] = identity("task-withdrawal.v1", result["withdrawal_check"])
    except (ReplayMismatch, TranslationMismatch) as exc:
        print(json.dumps(dict(status="rejected", diagnostic=exc.public)))
        return 1
    except Diagnostic as exc:
        print(json.dumps(dict(status="rejected", diagnostic=dict(
            code=exc.code, path=_public_path(exc), redacted=True))))
        return 1
    except (OSError, ValueError, RuntimeError, TimeoutExpired, RecursionError) as exc:
        print(json.dumps(dict(status="open", error=type(exc).__name__)))
        return 1
    print(json.dumps(result))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
