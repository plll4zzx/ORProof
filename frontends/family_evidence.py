"""Attach reviewed stack-family theorems to ordinary task reports and replay every revision."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from checks import freeze
from core.math import Diagnostic, fields, identity
from core.program import run
from core.revision import require
from core.wire import MODULE, REPORT
from formal import family_goal, family_graph as family, family_reuse, kernel
from frontends import family_revisions, task
from frontends.scope_proof import check_baseline

SCHEMA = "orproof.family-evidence.v2"


def snapshot(manifest, changes):
    fields(manifest, "/task", ("schema", "imports", "editable", "units", "transforms"))
    fields(manifest["imports"], "/imports", task.ROLES)
    documents = {k:task.source(freeze.ROOT, k, ref) for k, ref in manifest["imports"].items()}
    task.check_changes(changes)
    return task.compile_task(None, manifest, documents=documents), documents


def preview(raw, edits, baseline):
    """Check the last submitted revision before running an algorithm or loading proof code."""
    check_baseline(freeze.verify, baseline)
    changes = [] if edits is None else MODULE.parse(edits, "/changes")
    current, _ = snapshot(MODULE.parse(raw, "/task"), changes)
    for change in changes:
        current = current.revise(change)
    version = kernel.build(kernel.ROOT)
    kernel.lake(kernel.ROOT, "build", "ORProof.FamilySource").check_returncode()
    goal = family_goal.preview(current)
    check_baseline(freeze.verify, baseline)
    return dict(schema="orproof.family-goal-report.v1", baseline=baseline, toolchain=version,
                task_source=kernel.digest(raw), changes=None if edits is None else kernel.digest(edits),
                acceptance="open", **goal)


def reconstruct(manifest, changes, bundle, *, session=None, details=False, array_facts=False):
    """Share one snapshot between execution, local proofs and all-input proofs."""
    current, documents = snapshot(manifest, changes)
    family.context(bundle[0], current.index())
    version = kernel.build(kernel.ROOT)
    kernel.lake(kernel.ROOT, "build", *family.MODULES, *bundle[0]["modules"]).check_returncode()
    work = []
    report = task.execute(None, manifest, changes, prove=True, cold=session is None,
                          work=work, documents=documents, array_facts=array_facts)
    graphs = []
    options = dict(session=session, details=details)
    for change, entry in zip(changes, report["history"], strict=True):
        execution = run(current.revision.program, current.analysis, current.instance)
        graphs.append(family.graph(bundle, current, execution, entry["prior_exit"], version, **options))
        current = current.revise(change)
    task.match(current.index(), report["compiled"], "/compiled")
    graphs.append(family.graph(bundle, current, report["execution"], report["proof"], version, **options))
    if session is not None:
        attach_local(session.rows, graphs, work)
    return dict(task=report, revisions=graphs)


def attach_local(rows, graphs, work):
    """Only count actual cache hits and rechecks of the current translation."""
    attempts = iter(work)
    checked = set()
    for row, graph in zip(rows, graphs, strict=True):
        leaves = {leaf["site"]:leaf for node in graph["goals"].values() for leaf in node["local"]}
        if not leaves:
            continue
        observed = next(attempts, None)
        require(observed is not None and observed["revision"] == row["revision"] == graph["revision"]
                and not observed["cold"], "E_EVIDENCE", "/local", "current incremental revision", "mismatch")
        hits, fresh = observed["reused"], observed["rechecked"]
        require(len(hits)+len(fresh) == len(leaves) and set(hits+fresh) == leaves.keys()
                and all(leaves[k]["key"] in checked and leaves[k]["status"] == "proved" for k in hits),
                "E_EVIDENCE", "/local", "exact partition and proved local dependencies", "mismatch")
        checked.update(leaf["key"] for leaf in leaves.values() if leaf["status"] == "proved")
        row["local"] = observed
    require(next(attempts, None) is None, "E_EVIDENCE", "/local", "no extra work", "mismatch")


def resolve(profile, pin, manifest, changes):
    if profile != family.SCALAR:
        return family.package(profile, pin)
    require(not changes, "E_SCOPE", "/changes", "one frozen scalar candidate", "edits")
    current, _ = snapshot(manifest, changes)
    return family.scalar_package(current, pin)


def cold():
    request = REPORT.parse(REPORT.text(sys.stdin.buffer.read(REPORT.size+1), "/request"), "/request")
    manifest = MODULE.parse(request["task"], "/task")
    changes = [] if request["edits"] is None else MODULE.parse(request["edits"], "/changes")
    bundle = resolve(request["profile"], request["pin"], manifest, changes)
    report = reconstruct(manifest, changes, bundle, details=True, array_facts=request["array_facts"])
    sys.stdout.buffer.write(REPORT.encode(report, "/cold"))


def compare(raw, edits, binding, report):
    request = dict(task=raw, edits=edits, profile=binding["profile"], pin=binding["profile_pin"],
                   array_facts=binding.get("array_facts", False))
    run = subprocess.run([sys.executable, "-B", "-X", "utf8", "-c",
                          "from frontends.family_evidence import cold; cold()"],
                         cwd=freeze.ROOT, input=REPORT.encode(request, "/request"),
                         capture_output=True, timeout=1800)
    require(run.returncode == 0 and run.stdout == REPORT.encode(report, "/warm"),
            "E_EVIDENCE", "/cold", "identical single-file reconstruction", "mismatch")


def explain(rows, revisions):
    previous, closure = [], {}
    for row, graph in zip(rows, revisions, strict=True):
        require(row["revision"] == graph["revision"], "E_VERSION", "/reuse", "current revision", "mismatch")
        modules = row["modules"]
        delta = family_revisions.changes(previous, modules, row.pop("hits"))
        row["declarations"] = delta
        # Module reuse and use in an accepted theorem are different facts.
        current = graph.get("dependencies", {})
        row["theorems"] = {}
        for root in sorted(current.keys() | closure.keys()):
            old, new = set(closure.get(root, [])), set(current.get(root, []))
            row["theorems"][root] = dict(
                linked=root in current, added=sorted(new-old), removed=sorted(old-new),
                reused=sorted(new.intersection(delta["reused"])),
                goals=sorted(k for k,v in graph["goals"].items() if v.get("family", {}).get("theorem") == root))
        previous, closure = modules, current
    return rows


def review(raw, edits, baseline, profile, pin, *, saved=None, expected=None, shared=None, array_facts=False):
    binding = dict(task=kernel.digest(raw), changes=None if edits is None else kernel.digest(edits),
                   baseline=baseline, profile=profile, profile_pin=pin)
    schema = SCHEMA
    if array_facts:
        binding["array_facts"] = True
    if shared is not None:
        schema = "orproof.family-evidence.v4"
        binding["shared"] = shared
    replay = expected is not None
    require(replay == (saved is not None) and (not replay or
            (type(saved) is dict and saved.get("binding") == binding and identity(schema, saved) == expected)),
            "E_EVIDENCE", "/report", "original inputs and independently retained digest", "mismatch")
    check_baseline(freeze.verify, baseline)
    manifest = MODULE.parse(raw, "/task")
    changes = [] if edits is None else MODULE.parse(edits, "/changes")
    bundle = resolve(profile, pin, manifest, changes)
    if shared is None:
        report = reconstruct(manifest, changes, bundle, array_facts=array_facts)
    else:
        require(type(shared) is int and 0 < shared <= len(bundle[0]["proof"]), "E_SCOPE",
                "/shared", "reviewed proof prefix", "invalid")
        kernel.build(kernel.ROOT)
        with tempfile.TemporaryDirectory(dir=kernel.ROOT/".lake") as work:
            session = family_reuse.Session(Path(work), binding)
            report = reconstruct(manifest, changes, bundle, session=session, details=True, array_facts=array_facts)
        # Remove all session artifacts before launching a new interpreter.
        compare(raw, edits, binding, report)
        report.update(reuse=explain(session.rows, report["revisions"]), cold="identical_single_file")
    check_baseline(freeze.verify, baseline)
    result = dict(schema=schema, binding=binding, acceptance="open", **report)
    digest = identity(schema, result)
    require(not replay or digest == expected, "E_EVIDENCE", "/report", "identical cold reconstruction", "mismatch")
    return result, digest


def obligation(report):
    return report["approximation" if "approximation" in report else "optimality"]["obligation"]


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("op", choices=("goal", "run", "replay"))
    parser.add_argument("task", type=Path)
    parser.add_argument("--changes", type=Path)
    parser.add_argument("--baseline", required=True)
    parser.add_argument("--profile", help="reviewed Lean package in library/p7")
    parser.add_argument("--profile-pin", help="operator-approved digest of executable proof package")
    parser.add_argument("--shared", type=int, help="compile this many leading proof files independently")
    parser.add_argument("--array-facts", action="store_true", help="try guarded array invariants in local proofs")
    parser.add_argument("--report", type=Path, required=True)
    parser.add_argument("--expect")
    args = parser.parse_args(argv)
    try:
        replay = args.op == "replay"
        require((args.shared is None and not args.array_facts) or args.op != "goal",
                "E_SCOPE", "/shared", "run or replay only", "goal")
        require((args.profile is None) == (args.profile_pin is None) == (args.op == "goal"),
                "E_SCOPE", "/profile", "approved package only for run and replay", "mismatch")
        require(replay == (args.expect is not None), "E_SCOPE", "/expect", "digest only on replay", "mismatch")
        require(replay or not args.report.exists(), "E_SCOPE", "/report", "unused output", "exists")
        saved = REPORT.load(args.report, "/report") if replay else None
        raw = MODULE.read(args.task, "/task")
        edits = MODULE.read(args.changes, "/changes") if args.changes else None
        if args.op == "goal":
            result = preview(raw, edits, args.baseline)
            summary = dict(status="generated", digest=identity(result["schema"], result),
                           obligation=obligation(result), family="open", acceptance="open")
        else:
            result, digest = review(raw, edits, args.baseline, args.profile, args.profile_pin,
                                    saved=saved, expected=args.expect, shared=args.shared, array_facts=args.array_facts)
            summary = dict(status="replayed" if replay else "recorded", digest=digest,
                           typed_family=[g["status"] for g in result["revisions"]],
                           obligations=[obligation(g) for g in result["revisions"]],
                           failed_declarations=[g.get("failed_declarations", []) for g in result["revisions"]],
                           instance=result["task"]["proof"]["status"], acceptance="open")
            if args.array_facts:
                proofs = [entry["prior_exit"] for entry in result["task"]["history"]] + [result["task"]["proof"]]
                local = [proof["local"] for proof in proofs]
                summary.update(array_facts=[x["array_facts"]["status"] for x in local],
                               local_proved=[x.get("proved") for x in local],
                               local_pending=[x.get("pending") for x in local])
            if args.shared is not None:
                summary.update(cold=result["cold"], declarations=[
                    {k:len(v) for k,v in row["declarations"].items()} for row in result["reuse"]])
        if not replay:
            payload = REPORT.encode(result, "/report", newline=True)
            with args.report.open("xb") as out:
                out.write(payload)
        print(json.dumps(summary))
        return 0
    except Diagnostic as exc:
        error = exc.record()
    except (ValueError, TypeError, KeyError, OSError, RuntimeError, subprocess.SubprocessError) as exc:
        error = dict(code="E_REVIEW", reason=str(exc)[:240])
    print(json.dumps(dict(status="rejected", diagnostic=error, acceptance="open")))
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
