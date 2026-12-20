"""Check an executable specialization independently of the Python interpreter."""
from hashlib import sha256
from pathlib import Path
import subprocess

from core.math import Diagnostic, canonical, identity, loads
from core.problem import Instance
from core.program import run
from core.program.implementation import binding, interpreter
from .kernel import ROOT, audited_module, check_module, digest, lake
from .receipts import statement

SCHEMA = "orproof.refinement.v1"
UNSAVED = object()


def _artifact(adapter, program, task, proof, supplied):
    # The external file never enters the Lean process, even if its digest is supplied.
    source = ("import ORProof.Refinement\nimport Lean.Data.Json\n" + proof["target_source"] +
              adapter.implementation(program, task) + "run_cmd ORProof.audit `checkedExport\n")
    content = source.encode("utf8")
    backend = proof["receipt"]["backend"]
    problem = task.contract.problem
    manifest = dict(theorem=backend["id"], selector=program.selector,
                    inputs=[d.key() for d in problem.params], outputs=[d.key() for d in problem.decisions],
                    computation=task.computation.id,
                    source_sha256=sha256(content if supplied is None else supplied).hexdigest(),
                    library=digest((ROOT / "ORProof/Refinement.lean").read_text(encoding="utf8")),
                    generator=digest(Path(adapter.__file__).read_text(encoding="utf8")),
                    checker=digest(Path(__file__).read_text(encoding="utf8")))
    export = dict(id=identity("lean-export.v1", manifest), **manifest,
                  matches_generated=supplied is None or supplied == content,
                  expected_sha256=digest(source), expected_type=statement(source, "checkedExport"),
                  refinement="open", source=source, cost="open", binary_refinement="open")
    if not export["matches_generated"]:
        return dict(export, reason="export_mismatch")
    if backend["status"] != "proved":
        return dict(export, reason="abstract_proof_unavailable")
    declarations = [n["name"] for n in proof["graph"]["nodes"]] + ["checkedExport"]
    try:
        built = lake(ROOT, "build", "ORProof.Refinement")
        if built.returncode:
            raise RuntimeError(built.stdout)
        status, axioms, log = audited_module(ROOT, source, declarations, backend=check_module)
    except (OSError, RuntimeError, subprocess.TimeoutExpired) as exc:
        return dict(export, refinement="unknown", reason="backend_unavailable", detail=str(exc))
    if status != "accepted":
        return dict(export, reason=status, log=log)
    return dict(export, refinement="proved", axioms=axioms,
                observations=["minimum_score_legal_actions", "complete_trace", "result"],
                cost="bounded_loop_head_visits")


def _projection(program, task, record):
    main = program.procedures[0]
    heads = [i for i, block in enumerate(main.blocks) if block.op == "while"]
    visits = [sum(e["procedure"] == main.name and e["block"] == i for e in record["trace"]) for i in heads]
    point = record["output"]["point"][task.contract.problem.decisions[0].name]
    return [record["actions"], visits, point if type(point) is list else [point]]


def _sample(adapter, program, task, instance, export, fuel, limit):
    # Revalidate host data before rendering typed integer literals into Lean.
    data = instance
    try:
        if isinstance(instance, Instance):
            data = {key: canonical(value) for key, value in instance.parameters}
            task.contract.require_instance(instance)
        checked = task.contract.problem.bind(data)
        if isinstance(instance, Instance) and checked.id != instance.id:
            raise Diagnostic("E_SUBJECT", "/data", checked.id, instance.id)
    except Diagnostic as exc:
        return dict(input=data, applicability="inapplicable", comparison="unknown", diagnostic=exc.record())
    record = run(program, task, checked, fuel=fuel, limit=limit)
    row = dict(instance=checked.id, input=data, applicability="applicable",
               implementation=record["implementation"]["id"], export=export["id"],
               execution=record, comparison="unknown")
    if export["refinement"] != "proved":
        return dict(row, reason="export_unavailable")
    if "output" not in record:
        return dict(row, reason="incomplete_execution")
    if len(record["trace"]) > 4096 or record["cost"]["input"]["bits"] > 16384:
        return dict(row, reason="comparison_budget")
    call = adapter.observe(task, checked)
    command = f'#eval IO.println ("ORPROOF_SAMPLE " ++ (Lean.toJson ({call})).compress)\n'
    try:
        status, _, log = audited_module(ROOT, export["source"] + command, list(export["axioms"]), backend=check_module)
        lines = [s[len("ORPROOF_SAMPLE "):] for s in log.splitlines() if s.startswith("ORPROOF_SAMPLE ")]
        if status != "accepted" or len(lines) != 1:
            return dict(row, reason="evaluation_failed", log=log)
        observed = loads(lines[0])
    except (OSError, RuntimeError, Diagnostic, subprocess.TimeoutExpired) as exc:
        return dict(row, reason="evaluation_failed", detail=str(exc))
    python = _projection(program, task, record)
    if type(observed) is not list or len(observed) != 3:
        return dict(row, reason="invalid_observation")
    names = ("actions", "loop_head_visits", "decision")
    differences = [name for name, x, y in zip(names, python, observed)
                   if identity("observation", x) != identity("observation", y)]
    return dict(row, comparison="different" if differences else "matched", differences=differences,
                lean_observation=dict(zip(names, observed)), python_observation=dict(zip(names, python)))


def inspect(adapter, program, task, *, origin=None, supplied=None, instances=(), saved=UNSAVED,
            fuel=100000, limit=100000):
    """Adapter is a trusted, statically registered module. Saved data never selects code."""
    if any(type(x) is not int or x <= 0 for x in (fuel, limit)):
        raise Diagnostic("E_BUDGET", "/limits", "positive fuel and enumeration limit", [fuel, limit])
    proof = adapter.verify(program, task)
    export = _artifact(adapter, program, task, proof, supplied)
    samples = [_sample(adapter, program, task, i, export, fuel, limit) for i in instances]
    python = dict(binding=binding(program, task), environment=interpreter(), refinement="open",
                  family="open", complexity="open", evidence="differential" if any(
                      row["comparison"] != "unknown" for row in samples) else "none")
    status = "kernel_export_checked"
    if export["refinement"] != "proved":
        status = export["reason"]
    elif any(x["comparison"] == "different" for x in samples):
        status = "observation_mismatch"
    elif any(x["comparison"] == "unknown" for x in samples):
        status = "comparison_incomplete"
    report = dict(schema=SCHEMA, status=status, source=origin, proof=proof, export=export, python=python,
                  samples=samples, limits=dict(fuel=fuel, limit=limit))
    if saved is not UNSAVED:
        # Rebuild all dimensions, even if the old export or interpreter has changed.
        # An invalid archive cannot suppress an independent, current proof.
        if type(saved) is not dict:
            raise Diagnostic("E_TYPE", "/replay", "refinement receipt", type(saved).__name__)
        previous = {k: v for k, v in saved.items() if k != "replay"}
        changed = [k for k in sorted(set(report) | set(previous))
                   if k not in report or k not in previous or
                   identity("component", report[k]) != identity("component", previous[k])]
        report["replay"] = dict(status="changed" if changed else "matched", changed=changed)
    return report
