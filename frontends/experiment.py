"""Compare five order allocation programs against exhaustive search, without Lean."""
import argparse
import csv
from itertools import product
import json
from pathlib import Path
import sys

from checks.freeze import ROOT
from core.program import run
from frontends.compose import prepare

ASSEMBLY = ROOT / "examples/p7/assembly"
GRID = range(18)
PROGRAMS = ("match", "doubling", "direct", "limited", "serial")


def optimum(a, b):
    """Independent reference for this experiment, never used to discharge proofs."""
    return max(3*x+y for x, y in product(range(9), repeat=2) if x+y <= a and x <= b)


def experiment(case=None):
    inputs = [tuple(case)] if case is not None else product(GRID, repeat=2)
    reference = {(a, b): optimum(a, b) for a, b in inputs}
    rows = []
    results = {}
    for name in PROGRAMS:
        task = "limited-task.json" if name == "limited" else "match-task.json"
        _, current, plan = prepare(ASSEMBLY/task, ASSEMBLY/(name+".orp"))
        guarantee = current.analysis.guarantee
        if name == "limited":
            if (guarantee.kind, guarantee.reference, guarantee.amount) != ("ratio", "optimum", 2):
                raise ValueError("Expected a factor-two guarantee against the optimum")
        elif guarantee.kind != "optimal":
            raise ValueError(f"Expected optimality for {name}")
        exact = checked = steps = 0
        for (a, b), best in reference.items():
            outcome = run(current.revision.program, current.analysis,
                          current.instance.problem.bind(dict(a=a, b=b)))
            status = outcome["status"]
            count = outcome["counts"]["steps"]
            steps += count
            code = outcome.get("diagnostic", {}).get("code", "")
            x = y = value = None
            if status == "execution_checked":
                point = outcome["output"]["point"]
                x, y = point["x"], point["y"]
                value = 3*x+y
                factor = 2 if name == "limited" else 1
                if not (0 <= x <= min(b, 8) and 0 <= y <= 8 and x+y <= a and best <= factor*value):
                    raise ValueError((name, a, b, point, best))
                checked += 1
                exact += value == best
            elif (name, status, code) != ("serial", "execution_error", "E_INVARIANT"):
                raise ValueError((name, a, b, status, code))
            rows.append(dict(program=name, a=a, b=b, x=x, y=y, value=value, optimum=best,
                             steps=count, status=status, diagnostic=code))
        results[name] = dict(checked=checked, optimal=exact, steps=steps,
                             invariant_errors=len(reference)-checked,
                             program=plan["program"], task=plan["task"], entry=plan["entry"])
    return results, rows


def display(results, rows, case):
    if case is not None:
        print(f"Stock a={case[0]}, parts b={case[1]} | Best score: {rows[0]['optimum']}")
        print("Program    Kits  Singles  Score  Steps  Result")
        for row in rows:
            result = row["diagnostic"] or ("optimal" if row["value"] == row["optimum"]
                                           else "within 2x guarantee")
            x, y, score = ("-" if row[k] is None else row[k] for k in ("x", "y", "value"))
            print(f"{row['program']:10} {x:>4} {y:>8} {score:>6} {row['steps']:6}  {result}")
    else:
        print("Stock and parts from 0 to 17 | 324 inputs per program | 81 decisions per input")
        print("Program    Contract   Passed  Optimal  Invariant errors  Steps")
        for name, counts in results.items():
            contract = "2x" if name == "limited" else "optimal"
            print(f"{name:10} {contract:9} {counts['checked']:6} {counts['optimal']:8}"
                  f" {counts['invariant_errors']:17} {counts['steps']:6}")
        error = next((r for r in rows if r["diagnostic"]), None)
        if error:
            print(f"\nFirst {error['diagnostic']} in {error['program']}. Inspect this input with")
            print(f"  python -m frontends.experiment --case {error['a']} {error['b']}")
        limited = results["limited"]
        print(f"limited passed but missed the optimum on {limited['checked']-limited['optimal']} inputs.")
    print("Finite checks only. No Lean proofs were run.")


def main(argv=None, *, legacy=False):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", nargs=2, type=int, metavar=("STOCK", "PARTS"),
                        help="inspect a single grid input (each value from 0 to 17)")
    parser.add_argument("--json", action="store_true", help="print structured results")
    parser.add_argument("--csv", type=Path, help="write individual executions to a new file")
    args = parser.parse_args(argv)
    if args.case is not None and any(n not in GRID for n in args.case):
        parser.error("stock and parts must both be between 0 and 17")
    try:
        results, rows = experiment(args.case)
        if args.csv:
            with args.csv.open("x", encoding="utf8", newline="") as stream:
                writer = csv.DictWriter(stream, fieldnames=rows[0], lineterminator="\n")
                writer.writeheader()
                writer.writerows(rows)
    except FileExistsError:
        parser.error("CSV already exists. Choose a new filename.")
    except (OSError, ValueError, RuntimeError) as exc:
        print(f"Experiment failed: {exc}", file=sys.stderr)
        return 1
    if legacy:
        print(json.dumps(results, indent=2))
    elif args.json:
        print(json.dumps(dict(schema="orproof.experiment.v1", typed_family="not_run",
                              results=results, cases=rows)))
    else:
        display(results, rows, args.case)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
