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
from frontends import compose_series as series, family_evidence as evidence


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
    profile, pin, kit = series.select(current)
    index = current.index()
    goal = family_goal.description(current)
    sites = [dict(kind=g["kind"], path=g["path"], line=index["origin_map"][g["id"]].get("line"))
             for g in index["goals"] if "path" in g]
    plan = dict(base=base.task_ref, original=original_source, task=current.task_ref, program=index["program_ref"],
                revision=current.id, source=kernel.digest(raw), profile=pin, kit=kit,
                imports=manifest["imports"], context=profile["context"], goal=goal,
                components=[r["file"] for r in profile["proof"]], entry=profile["source"]["file"],
                sites=sites)
    return raw, current, plan


def sample(current, plan):
    plan_id = identity("orproof.scalar-plan.v1", plan)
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
    return result, identity("stack-machine.run", execution)


def evaluate(raw, current, plan, **options):
    return evaluate_many([(raw, current, plan)], **options)


def evaluate_many(candidates, *, baseline=None, report=None, expect=None, approved=None):
    plans = [plan for _, _, plan in candidates]
    require(1 <= len(plans) <= 8 and len({p["task"] for p in plans}) == len(plans),
            "E_SCOPE", "/tasks", "1..8 distinct tasks", len(plans))
    batch = len(plans) > 1
    plan = dict(plans=plans) if batch else plans[0]
    plan_id = identity("orproof.series-plan.v1" if batch else "orproof.scalar-plan.v1", plan)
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
    samples, records = zip(*(sample(current, p) for _, current, p in candidates))
    result = (dict(schema="orproof.compose-batch.v1", items=list(samples), plan_id=plan_id, acceptance="open")
              if batch else samples[0])
    if baseline is None or any(item["sample"] not in ("execution_checked", "counterexample") for item in samples):
        return result
    if not batch and plan["kit"] == family.SCALAR_PIN:
        full, digest = evidence.review(candidates[0][0], None, baseline, family.SCALAR, plan["profile"],
                                       shared=len(plan["components"]), saved=saved, expected=proof_digest)
        proofs, rows = [full], full["reuse"]
    else:
        full, digest = series.review(candidates, baseline, saved, proof_digest)
        proofs, rows = full["reports"], full["changes"]
    for (_, current, p), record, item, proof, row in zip(candidates, records, samples, proofs, rows, strict=True):
        graph, = proof["revisions"]
        require(graph["task"] == p["task"] and graph["program"] == p["program"] and
                graph["revision"] == p["revision"] and graph[family_goal.goal_field(current)] == p["goal"] and
                graph["record"] == record,
                "E_EVIDENCE", "/candidate", "same program, execution and obligation", "mismatch")
        item.update(typed_family=graph["status"], instance_proof=proof["task"]["proof"]["status"],
                    failed_declarations=graph.get("failed_declarations", []),
                    dependencies=graph.get("dependencies", {}).get(graph.get("theorem"), []),
                    cold=full["cold"], runtime_refinement=graph["runtime_refinement"],
                    verification=series.costs(row))
    envelope = dict(schema="orproof.composed-report.v1", plan=plan, proof_digest=digest, proof=full)
    receipt = identity(envelope["schema"], envelope)
    require(expect is None or expect == receipt, "E_EVIDENCE", "/report", "identical replay", "mismatch")
    result.update(cold=full["cold"], digest=receipt, proof_digest=digest, replayed=expect is not None)
    if report is not None and expect is None:
        payload = REPORT.encode(envelope, "/report", newline=True)
        with report.open("xb") as stream:
            stream.write(payload)
    return result


def display(result):
    if "items" in result:
        for item in result["items"]:
            display(item)
        print("Batch plan", result["plan_id"])
        if "digest" in result:
            print("Replayed" if result["replayed"] else "Digest", result["digest"])
        return
    plan = result["plan"]
    print("Program", plan["imports"]["program"]["path"])
    print("Plan", result["plan_id"])
    print("Proof entry", plan["entry"])
    if plan["kit"] == series.SEQUENCE_KIT:
        print("Loop continuation", plan["components"][-1])
    print("Obligation", plan["goal"]["obligation"])
    for site in plan["sites"]:
        if site["kind"] != "definedness":
            print(f"  {site['line'] or site['path']}  {site['kind']}")
    print("Sample", result["sample"], json.dumps(result["output"]), "steps", result["counts"]["steps"])
    if "diagnostic" in result:
        print("Failure at line", result["line"], json.dumps(result["diagnostic"]))
    print("Lean family", result["typed_family"])
    if "verification" in result:
        cost = result["verification"]
        print("Family modules checked", cost["family_modules"], "source bytes", cost["family_source_bytes"],
              "cold bytes", cost["cold_family_source_bytes"], "library declarations reused",
              cost["reused_declarations"], "local goals rechecked", cost["local_rechecked"])
        print("Instance proof", result["instance_proof"], "cold check", result["cold"])
        if result["failed_declarations"]:
            print("Unproved", ", ".join(result["failed_declarations"]))
        if "digest" in result:
            print("Replayed" if result["replayed"] else "Digest", result["digest"])
        print("Host runtime correspondence and acceptance remain open.")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task", type=Path)
    parser.add_argument("--also", type=Path, action="append", default=[], metavar="TASK",
                        help="append an independent task (substitutions apply only to the first task)")
    parser.add_argument("--program", type=Path, help="substitute a local ORProof source file")
    parser.add_argument("--instance", type=Path, help="substitute a local instance file")
    parser.add_argument("--plan", help="require a previously reviewed plan digest")
    parser.add_argument("--prove", metavar="BASELINE", help="run the pinned scalar kit with Lean")
    parser.add_argument("--report", type=Path, help="new evidence file, or original file for replay")
    parser.add_argument("--expect", help="replay with a separately saved evidence digest")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args(argv)
    try:
        require(len(args.also) < 8, "E_BUDGET", "/also", "at most seven further tasks", len(args.also))
        candidates = [prepare(args.task, args.program, args.instance), *(prepare(t) for t in args.also)]
        result = evaluate_many(candidates, baseline=args.prove,
                               report=args.report, expect=args.expect, approved=args.plan)
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        error = exc.record() if isinstance(exc, Diagnostic) else dict(code="E_RUN", message=str(exc))
        print(json.dumps(dict(status="rejected", diagnostic=error)), file=sys.stderr)
        return 1
    if args.json:
        print(json.dumps(result, sort_keys=True))
    else:
        display(result)
    return 0 if all(item["sample"] == "execution_checked" and
                    (args.prove is None or item["typed_family"] == "proved")
                    for item in result.get("items", [result])) else 2


if __name__ == "__main__":
    raise SystemExit(main())
