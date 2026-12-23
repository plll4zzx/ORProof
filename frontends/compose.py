"""Try another ORProof program on a fixed task and optionally check its family theorem."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys

from checks import freeze
from core.math import Diagnostic, identity
from core.program import run
from core.revision import require
from core.wire import MODULE, REPORT
from formal import family_goal, family_graph as family, kernel
from frontends import family_evidence as evidence


def replacement(path, role):
    path = path.resolve()
    loc = "/imports/" + role
    require(path.is_relative_to(freeze.ROOT) and path.is_file(), "E_SCOPE", loc,
            "file under source root", "outside or missing")
    text = MODULE.read(path, loc).replace("\r\n", "\n")
    return dict(path=path.relative_to(freeze.ROOT).as_posix(), sha256=kernel.digest(text))


def prepare(source, program=None, instance=None):
    """Check the original imports before compiling a separate, content-bound task."""
    raw = MODULE.read(source, "/task")
    original_source = kernel.digest(raw)
    original = MODULE.parse(raw, "/task")
    base, _ = evidence.snapshot(original, [])
    manifest = deepcopy(original)
    for role, path in (("program", program), ("instance", instance)):
        if path is not None:
            manifest["imports"][role] = replacement(path, role)
    if manifest != original:
        raw = MODULE.encode(manifest, "/task").decode("utf8")
    current, _ = evidence.snapshot(manifest, [])
    profile, pin = family.scalar_profile(current)
    index = current.index()
    goal = family_goal.description(current)
    sites = [dict(kind=g["kind"], path=g["path"], line=index["origin_map"][g["id"]].get("line"))
             for g in index["goals"] if "path" in g]
    plan = dict(base=base.task_ref, original=original_source, task=current.task_ref, program=index["program_ref"],
                revision=current.id, source=kernel.digest(raw), profile=pin, kit=family.SCALAR_PIN,
                imports=manifest["imports"], context=profile["context"], goal=goal,
                components=[r["file"] for r in profile["proof"]], entry=profile["source"]["file"],
                sites=sites)
    return raw, current, plan


def evaluate(raw, current, plan, *, baseline=None, report=None, expect=None, approved=None):
    plan_id = identity("orproof.scalar-plan.v1", plan)
    require(approved is None or plan_id == approved, "E_VERSION", "/plan", "reviewed plan", "changed")
    require((baseline is not None or report is None) and (expect is None or report is not None),
            "E_SCOPE", "/report", "proof to record, digest only on replay", "invalid")
    if report is not None and expect is None:
        require(not report.exists(), "E_SCOPE", "/report", "unused output", "exists")
    if baseline is not None:
        evidence.check_baseline(freeze.verify, baseline)
    saved = None
    proof_digest = None
    if expect is not None:
        envelope = REPORT.load(report, "/report")
        require(type(envelope) is dict and envelope.get("plan") == plan and
                envelope.get("schema") == "orproof.composed-report.v1" and
                identity(envelope["schema"], envelope) == expect and
                type(envelope.get("proof_digest")) is str and type(envelope.get("proof")) is dict,
                "E_EVIDENCE", "/report", "original plan and retained report digest", "mismatch")
        saved, proof_digest = envelope["proof"], envelope["proof_digest"]
    execution = run(current.revision.program, current.analysis, current.instance)
    result = dict(schema="orproof.compose.v1", plan=plan, plan_id=plan_id, acceptance="open",
                  sample=execution["status"], output=execution.get("output"), counts=execution["counts"],
                  typed_family="not_run")
    if execution["status"] not in ("execution_checked", "counterexample"):
        diagnostic = execution.get("diagnostic", {})
        path = diagnostic.get("path", "")
        origin = max((s for s in plan["sites"] if path == s["path"] or path.startswith(s["path"]+"/")),
                     key=lambda s: len(s["path"]), default={})
        result.update(diagnostic=diagnostic, line=origin.get("line"))
        return result
    if baseline is None:
        return result
    full, digest = evidence.review(raw, None, baseline, family.SCALAR, plan["profile"],
                                   shared=len(plan["components"]), saved=saved, expected=proof_digest)
    graph, = full["revisions"]
    require(graph["task"] == plan["task"] and graph["program"] == plan["program"] and
            graph["revision"] == plan["revision"] and graph[family_goal.goal_field(current)] == plan["goal"] and
            graph["record"] == identity("stack-machine.run", execution),
            "E_EVIDENCE", "/candidate", "same program, execution and obligation", "mismatch")
    envelope = dict(schema="orproof.composed-report.v1", plan=plan, proof_digest=digest, proof=full)
    receipt = identity(envelope["schema"], envelope)
    require(expect is None or expect == receipt, "E_EVIDENCE", "/report", "identical replay", "mismatch")
    result.update(typed_family=graph["status"], instance_proof=full["task"]["proof"]["status"],
                  failed_declarations=graph.get("failed_declarations", []),
                  dependencies=graph.get("dependencies", {}).get(graph.get("theorem"), []),
                  cold=full["cold"], runtime_refinement=graph["runtime_refinement"],
                  digest=receipt, proof_digest=digest, replayed=expect is not None)
    if report is not None and expect is None:
        payload = REPORT.encode(envelope, "/report", newline=True)
        with report.open("xb") as stream:
            stream.write(payload)
    return result


def display(result):
    plan = result["plan"]
    print("Program", plan["imports"]["program"]["path"])
    print("Plan", result["plan_id"])
    print("Proof entry", plan["entry"])
    print("Obligation", plan["goal"]["obligation"])
    for site in plan["sites"]:
        if site["kind"] != "definedness":
            print(f"  {site['line'] or site['path']}  {site['kind']}")
    print("Sample", result["sample"], json.dumps(result["output"]), "steps", result["counts"]["steps"])
    if "diagnostic" in result:
        print("Failure at line", result["line"], json.dumps(result["diagnostic"]))
    print("Lean family", result["typed_family"])
    if "digest" in result:
        print("Instance proof", result["instance_proof"], "cold check", result["cold"])
        if result["failed_declarations"]:
            print("Unproved", ", ".join(result["failed_declarations"]))
        print("Replayed" if result["replayed"] else "Digest", result["digest"])
        print("Host runtime correspondence and acceptance remain open.")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task", type=Path)
    parser.add_argument("--program", type=Path, help="substitute a local ORProof source file")
    parser.add_argument("--instance", type=Path, help="substitute a local instance file")
    parser.add_argument("--plan", help="require a previously reviewed plan digest")
    parser.add_argument("--prove", metavar="BASELINE", help="run the pinned scalar kit with Lean")
    parser.add_argument("--report", type=Path, help="new evidence file, or original file for replay")
    parser.add_argument("--expect", help="replay with a separately saved evidence digest")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args(argv)
    try:
        result = evaluate(*prepare(args.task, args.program, args.instance), baseline=args.prove,
                          report=args.report, expect=args.expect, approved=args.plan)
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        error = exc.record() if isinstance(exc, Diagnostic) else dict(code="E_RUN", message=str(exc))
        print(json.dumps(dict(status="rejected", diagnostic=error)), file=sys.stderr)
        return 1
    if args.json:
        print(json.dumps(result, sort_keys=True))
    else:
        display(result)
    return 0 if result["sample"] == "execution_checked" and (
        args.prove is None or result["typed_family"] == "proved") else 2


if __name__ == "__main__":
    raise SystemExit(main())
