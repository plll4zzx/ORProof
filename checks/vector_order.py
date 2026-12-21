"""Recheck a binary vector instance against its original sources and Mathlib's order predicates."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from core.analysis import compare
from core.math import identity, load
from core.problem.definedness import audit as audit_domains
from core.program import run
from core.wire import MODULE, REPORT
from formal import kernel, named, revision, vector_task
from frontends.task import _checked_text, check_changes, compile_task, source

BRIDGE = kernel.ROOT / "bridge"
SCHEMA = "orproof.vector-order.v4"
MANIFEST = "bf676ed85dd14ee37778ba5ab37959d7a6083d97ce5435c4ebc8076e2e12a2e8"
CONFIG = "bb0e66ae283f45ab5f91f1e49c1d5452158f7e8811a8a5b18c90fc455114b397"
THEOREMS = ("ORProof.VectorTask.exitLeast", "ORProof.VectorTask.exitGreatest",
            "ORProof.VectorTask.totalDomain", "reviewAllDomains", "reviewDecisions", "reviewSites",
            "reviewExit", "reviewOrder", "reviewSize", "reviewDomain", "reviewReferenceDomain", *named.AUDITS)
MODULES = """
run_cmd do
  let env ← Lean.getEnv
  IO.println s!"ORPROOF_COUNT {env.header.moduleNames.size}"
  for name in env.header.moduleNames do
    IO.println s!"ORPROOF_IMPORT {name} {← Lean.findOLean name}"
"""


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def checkout(path, rev):
    def git(*args):
        result = subprocess.run(["git", "--no-optional-locks", *args], cwd=path, capture_output=True,
                                timeout=30, check=True)
        return result.stdout.strip()
    require(not path.is_symlink() and (path/".git").is_dir() and
            git("rev-parse", "HEAD") == rev.encode() and not git("status", "--porcelain"),
            "package revision or worktree")


def packages(root):
    manifest = root/"lake-manifest.json"
    require(kernel.digest(manifest.read_text(encoding="utf8")) == MANIFEST and
            kernel.digest((root/"lakefile.toml").read_text(encoding="utf8")) == CONFIG,
            "bridge dependency lock")
    pins = {}
    for row in load(manifest)["packages"]:
        if row["type"] == "git":
            name = row["name"]
            checkout(root/".lake/packages"/name, row["rev"])
            pins[name] = row["rev"]
    return pins


def imported(log, roots):
    """Keep per-module identities, with no machine-specific paths in the report."""
    modules, counts = {}, []
    for line in log.splitlines():
        if line.startswith("ORPROOF_COUNT "):
            counts.append(int(line.split(" ", 1)[1]))
        if not line.startswith("ORPROOF_IMPORT "):
            continue
        _, name, location = line.split(" ", 2)
        path = (BRIDGE/location).resolve(strict=True)
        require(name not in modules and kernel.NAME.fullmatch(name), "duplicate or invalid import")
        suffix = Path(*name.split(".")).with_suffix(".olean")
        owners = [k for k, root in roots.items() if path.is_relative_to(root) and path.relative_to(root) == suffix]
        require(len(owners) == 1, "unexpected Lean module path")
        modules[name] = dict(package=owners[0], sha256=sha256(path.read_bytes()).hexdigest())
    require(counts == [len(modules)], "incomplete module list")
    for name, package in (("Init.Prelude", "lean"), ("ORProof.VectorTask", "ORProofF0"),
                          ("ORProof.Expected", "ORProofF0"), ("ORProof.Reachability", "ORProofF0"), ("ORProof.Named", "ORProofF0"),
                          ("Mathlib.Order.Bounds.Basic", "mathlib"), ("Mathlib.Data.Int.Order.Basic", "mathlib")):
        require(modules.get(name, {}).get("package") == package, "missing or misplaced dependency")
    return modules


def literal_sites(report):
    """Translate only the fields independently computed by Lean."""
    literals = []
    for row in report["goals"]:
        path, rule, count = row["path"], row["rule"], row["reached"]
        require(type(count) is int and count >= 0 and type(path) is str and
                row["module"] == ("contract" if path.startswith("/contract/") else "problem"),
                "invalid domain row")
        if rule == "natural_extent":
            rule = row["empty"]
            require(rule in ("zero", "default"), "unknown empty reduction")
        else:
            require(rule in ("positive_divisor", "index") and "empty" not in row, "unknown rule")
        guards = ",".join(f'({json.dumps(g["when"])},{json.dumps(g["path"])})' for g in row["context"])
        literals.append(f'⟨{json.dumps(path)},{json.dumps(rule)},[{guards}],{count}⟩')
    return "["+",".join(literals)+"]"


def expected(root, manifest, current, execution, *, documents=None):
    """Derive the expected type without consulting the proof producer's source or metadata."""
    docs = {}
    for k in ("problem", "instance", "contract"):
        ref = manifest["imports"][k]
        docs[k] = source(root, k, ref) if documents is None else _checked_text(k, ref, documents[k])
    raw = " ".join(json.dumps(text, ensure_ascii=False) for text in docs.values())
    point = execution["output"]["point"]
    xs = point[current.instance.problem.decisions[0].name]
    require(all(type(x) is int and x in (0, 1) for x in xs), "binary point")
    evaluation = current.instance.evaluate(point)
    comparison = compare(current.analysis, current.instance, limit=256)
    require(evaluation.feasible and comparison.status == "instance_checked" and
            execution["status"] in ("execution_checked", "counterexample"), "incomplete decision")
    v, opt, ref = evaluation.objective, comparison.optimum, comparison.benchmark
    require(all(type(x) is int for x in (v, opt, ref)), "integer quantities")
    ok = execution["status"] == "execution_checked"
    order = "Least" if evaluation.direction == "minimize" else "Greatest"
    indices = " ".join(f"i{i}" for i in range(len(xs)))
    forall = f"∀ ({indices} : Fin 2), " if indices else ""
    bits = ",".join(f"(i{i}.val : Int)" for i in range(len(xs)))
    report = audit_domains(current)
    require(type(report["decisions"]) is int and report["decisions"] > 0, "decision count")
    appendix = f"""
open ORProof.VectorTask
def reviewed : Model := readVectorModel {raw}
theorem reviewExit : Exit reviewed {json.dumps(xs)} ({v}) ({opt}) ({ref}) {str(ok).lower()} :=
  sourceExit
theorem reviewOrder : Is{order} (values reviewed) ({opt}) :=
  exit{order} reviewExit (by decide +kernel)
theorem reviewSize : reviewed.size = {len(xs)} := by decide +kernel
theorem reviewDomain : {forall}ModelDomain reviewed [{bits}] := sourceDomain
theorem reviewReferenceDomain : ∀ t, reviewed.bound = some t → Domain reviewed [] [] t :=
  sourceReferenceDomain
theorem reviewAllDomains : ∀ p, ORProof.Semantics.inside (ORProof.VectorTask.variables reviewed) p →
    ModelDomain reviewed p := totalDomain (v := ({opt})) (by decide +kernel)
theorem reviewDecisions : (ORProof.Semantics.box (ORProof.VectorTask.variables reviewed)).length =
    {report["decisions"]} := by decide +kernel
theorem reviewSites : domainSites reviewed = some {literal_sites(report)} := by decide +kernel
"""
    appendix += named.obligations(docs["problem"], docs["contract"])
    return appendix, dict(binding="named_fold_resolution", point=point, objective=v, optimum=opt, benchmark=ref,
                          domain_report=report["digest"], sites=len(report["goals"]),
                          decisions=report["decisions"],
                          order="Is"+order, contract_met=ok, direction=evaluation.direction)


def compose(code, names, appendix):
    bridge = (BRIDGE/"VectorOrder.lean").read_text(encoding="utf8")
    imports, body = bridge.split("\n\n", 1)
    # Import the math library in the same kernel session as the actual decision proof.
    audit = "".join(f"run_cmd ORProof.audit `{name}\n" for name in THEOREMS)
    return (imports+"\nimport ORProof.Reachability\nimport ORProof.Named\n"+code+"\n"+body+appendix+audit+MODULES,
            [*names, *THEOREMS])


def environment(baseline):
    from checks.freeze import verify
    require(verify(expect=baseline)["status"] == "unchanged", "protected source drift")
    pins = packages(BRIDGE)
    pin = (BRIDGE/"lean-toolchain").read_text().strip()
    require(pin == (kernel.ROOT/"lean-toolchain").read_text().strip(), "different toolchains")
    version = kernel.lake(BRIDGE, "env", "lean", "--version")
    require(version.returncode == 0 and version.stdout.strip().startswith(
            "Lean (version "+pin.split(":v")[-1]+","), "Lean version")
    prefix = kernel.lake(BRIDGE, "env", "lean", "--print-prefix")
    require(prefix.returncode == 0 and Path(prefix.stdout.strip()).is_absolute(), "Lean prefix")
    roots = {k: (BRIDGE/".lake/packages"/k/".lake/build/lib/lean").resolve() for k in pins}
    roots.update(lean=(Path(prefix.stdout.strip())/"lib/lean").resolve(),
                 ORProofF0=(kernel.ROOT/".lake/build/lib/lean").resolve())
    return dict(baseline=baseline, manifest=MANIFEST, config=CONFIG,
                packages=pins, toolchain=version.stdout.strip()), roots


def prepare(root, manifest, changes, *, documents=None):
    check_changes(changes)
    current = compile_task(root, manifest, documents=documents)
    for change in changes:
        current = current.revise(change)
    require(vector_task.applies(current) and not current.analysis.computation.oracles,
            "expected a local integer vector task")
    execution = run(current.revision.program, current.analysis, current.instance)
    require(execution.get("output", {}).get("kind") == "solution", "expected a returned point")
    appendix, claim = expected(root, manifest, current, execution, documents=documents)
    code, names, result = revision.decision_module(current, execution)
    combined, declarations = compose(code, names, appendix)
    subject = dict(task=current.task_ref, revision=current.id, program=current.revision.program.id,
                  contract=current.analysis.contract.id, reference=current.analysis.reference_id,
                  inputs=manifest["imports"], changes=identity("ordered-changes", changes),
                  decision=claim, producer=kernel.digest(code), host_claims=result["source_check"]["host_claims"],
                  module=kernel.digest(combined), expected=kernel.digest(appendix))
    return combined, declarations, subject


def certify(root, manifest, changes, baseline):
    combined, declarations, subject = prepare(root, manifest, changes)
    env, roots = environment(baseline)
    built = kernel.lake(kernel.ROOT, "build", "ORProof.Reachability", "ORProof.Named")
    require(built.returncode == 0, "vector library build")
    status, axioms, log = kernel.audited_module(BRIDGE, combined, declarations)
    require(status == "accepted", "Lean order review "+status)
    env["modules"] = imported(log, roots)
    require(env["packages"] == packages(BRIDGE), "dependency change during review")
    result = dict(schema=SCHEMA, status="kernel_checked", scope="instance_decision",
                  **subject, environment=env, axioms=axioms,
                  trust=["host_assembly", "text_and_lean_json_decoding", "python_execution",
                         "lean_lake_and_compiled_dependencies", "local_filesystem"],
                  translation_proof="open", runtime_refinement="open", family="open",
                  publication="withheld", acceptance="open")
    return dict(result, id=identity(SCHEMA, result))


def match(actual, saved, expect):
    require(actual["id"] == expect and identity(SCHEMA, saved) == identity(SCHEMA, actual),
            "receipt or independent identity mismatch")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task", type=Path)
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--baseline", required=True, help="independently retained protected source identity")
    parser.add_argument("--changes", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--output", type=Path)
    mode.add_argument("--replay", type=Path)
    parser.add_argument("--expect", help="receipt identity required for replay")
    args = parser.parse_args()
    try:
        require(bool(args.replay) == (args.expect is not None), "replay needs a separate identity")
        manifest = MODULE.load(args.task, "/task")
        changes = MODULE.load(args.changes, "/changes") if args.changes else []
        saved = REPORT.load(args.replay, "/receipt") if args.replay else None
        result = certify(args.root.resolve(), manifest, changes, args.baseline)
        if args.replay:
            match(result, saved, args.expect)
        else:
            data = REPORT.encode(result, "/receipt", newline=True)
            with args.output.open("xb") as out:
                out.write(data)
        print(json.dumps(dict(id=result["id"], status=result["status"], decision=result["decision"],
                              modules=len(result["environment"]["modules"]), declarations=len(result["axioms"]),
                              acceptance="open")))
        return 0
    except (ValueError, KeyError, OSError, TypeError, RuntimeError, subprocess.SubprocessError):
        print(json.dumps(dict(status="rejected", acceptance="open")))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
