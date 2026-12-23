"""Compare five ORProof programs against exhaustive enumeration on a finite grid."""
import argparse
import csv
from itertools import product
import json
from pathlib import Path

from core.program import run
from frontends.compose import prepare
from tests.p7.unweighted import ROOT

ASSEMBLY = ROOT / "examples/p7/assembly"


def experiment():
    rows = []
    results = {}
    for name in ("match", "doubling", "direct", "limited", "serial"):
        task = "limited-task.json" if name == "limited" else "match-task.json"
        _, current, plan = prepare(ASSEMBLY/task, ASSEMBLY/(name+".orp"))
        exact = checked = steps = 0
        for a, b in product(range(18), repeat=2):
            best = max(3*x+y for x, y in product(range(9), repeat=2) if x+y <= a and x <= b)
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
        results[name] = dict(checked=checked, optimal=exact, steps=steps, invariant_errors=324-checked,
                             program=plan["program"], task=plan["task"], entry=plan["entry"])
    return results, rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", type=Path, help="new file for individual executions")
    args = parser.parse_args()
    totals, cases = experiment()
    if args.csv:
        with args.csv.open("x", encoding="utf8", newline="") as stream:
            writer = csv.DictWriter(stream, fieldnames=cases[0], lineterminator="\n")
            writer.writeheader()
            writer.writerows(cases)
    print(json.dumps(totals, indent=2))
