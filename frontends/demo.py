"""Run the capacity experiment using the standard task compiler and runtime."""
import argparse
from itertools import product
import json
from pathlib import Path
import subprocess
import sys

from core.math import Diagnostic
from core.program import run
from core.wire import MODULE
from frontends import task

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples/p7/spare"
PROGRAMS = ("batch", "residual", "withhold")
PROFILE = "ScalarWhile.json"
PROFILE_PIN = "bf0fcaf3196a0754e17b4ac9f41d1a02d77509786399ce1d1dc466b39711fd93"


def execute(current, instance):
    row = run(current.revision.program, current.analysis, instance)
    if row["status"] not in ("execution_checked", "counterexample"):
        raise RuntimeError(f"Unexpected runtime result: {row['status']}")
    return dict(status=row["status"], x=row["output"]["point"]["x"], steps=row["counts"]["steps"])


def experiment(baseline=None):
    rows = []
    shared = None
    for name in PROGRAMS:
        raw = MODULE.read(EXAMPLES / f"{name}-task.json", "/task")
        manifest = MODULE.parse(raw, "/task")
        common = {k: v for k, v in manifest["imports"].items() if k != "program"}
        if shared is not None and shared != common:
            raise ValueError("Tasks disagree on the problem, contract or other shared inputs")
        shared = common
        current = task.compile_task(ROOT, manifest)
        instance = current.instance
        sample = execute(current, instance)
        failures = []
        steps = 0
        for n, q in product(range(41), range(5)):
            result = execute(current, instance.problem.bind(dict(n=n, q=q)))
            steps += result["steps"]
            if result["status"] == "counterexample":
                failures.append(dict(n=n, q=q, **result))
        row = dict(program=name, task=current.task_ref, sample=sample, steps=steps,
                   counterexamples=failures, typed_family="not_run")
        if baseline is not None:
            from frontends import family_evidence
            print(f"Checking {name} with Lean...", file=sys.stderr, flush=True)
            report, digest = family_evidence.review(raw, None, baseline, PROFILE, PROFILE_PIN, shared=5)
            graph, = report["revisions"]
            if graph["task"] != current.task_ref or graph["program"] != current.revision.program.id:
                raise ValueError("Evidence does not match the measured program")
            row.update(typed_family=graph["status"], instance_proof=report["task"]["proof"]["status"],
                       cold=report["cold"], digest=digest, runtime_refinement=graph["runtime_refinement"],
                       failed_declarations=graph.get("failed_declarations", []))
        rows.append(row)
    return dict(schema="orproof.demo.v1", sample=dict(instance.parameters), grid={"n": [0, 40], "q": [0, 4]},
                cases=41*5, programs=rows, baseline=baseline, acceptance="open")


def display(result):
    n, q = result["sample"]["n"], result["sample"]["q"]
    print(f"ORProof | Extra orders without adding a batch | sample n={n}, q={q}")
    print("Grid: n=0..40, q=0..4. Steps count ORProof instructions across the grid.")
    print(f"{'program':<12} {'sample x':>8} {'checked':>10} {'failures':>9} {'steps':>7}  Lean family")
    for row in result["programs"]:
        errors = row["counterexamples"]
        checked = f"{result['cases'] - len(errors)}/{result['cases']}"
        print(f"{row['program']:<12} {row['sample']['x']:>8} {checked:>10} {len(errors):>9}"
              f" {row['steps']:>7}  {row['typed_family']}")
        if errors:
            first = errors[0]
            print(f"  First counterexample: n={first['n']}, q={first['q']}, returned x={first['x']}")
    if result["baseline"] is None:
        print("Finite checks only. Use --prove BASELINE to check the typed programs with Lean.")
    else:
        print("Lean checks the typed programs. Host runtime correspondence and acceptance remain open.")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="include all counterexamples in JSON")
    parser.add_argument("--prove", metavar="BASELINE", help="also run Lean using the reviewed source pin")
    args = parser.parse_args(argv)
    try:
        result = experiment(args.prove)
    except (Diagnostic, OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        print(f"Demo failed: {exc}", file=sys.stderr)
        return 1
    if args.json:
        print(json.dumps(result, sort_keys=True))
    else:
        display(result)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
