"""B14. Compare the graph codecs to a direct matrix calculation over 576 settings."""
from itertools import product
from pathlib import Path
import json

from core.math import load
from library.allocation.data import snapshot
from library.allocation.model import formulate

TASK = Path(__file__).resolve().parents[2] / "examples/production/task.json"


def plans():
    # Independent reference from the case definition, no translated terms or graph.
    base = ((2, 0, 0, 0), (1, 1, 0, 0), (0, 2, 0, 0))
    rows = [r for r in product(range(3), repeat=4) if sum(r) == 2]
    for plan in product(rows, repeat=3):
        if not plan[0][0]:
            continue
        moved = sum(abs(u - v) for a, b in zip(plan, base) for u, v in zip(a, b)) // 2
        yield tuple(map(sum, zip(*plan))), moved, not (plan[0][1] or plan[0][3])


def run():
    spec = load(TASK)
    candidates = list(plans())
    reports = []
    for cap in product(range(4), range(4), range(3), range(3)):
        spec["scenarios"]["loss2"]["capacity"] = [*cap[:2], 0, 0]
        row = spec["scenarios"]["repair2"]
        row["capacity"] = list(cap)
        for price in (3, 8):
            row["price"][-1] = price
            snap = snapshot(spec, "repair2")
            _, exact, relaxed = formulate(snap)
            for model, deadline in ((exact, True), (relaxed, False)):
                expected = min(((a + b + 7*c + price*d, moved)
                                for (a, b, c, d), moved, timely in candidates
                                if (timely or not deadline) and a <= cap[0] and b <= cap[1]
                                and c <= cap[2] and d <= cap[3]), default=None)
                candidate = model.candidate()
                result = model.replay(candidate)
                actual = result.get("lower")
                reports.append(dict(capacity=cap, price=price, deadline=deadline, snapshot=snap.id,
                                    expected=expected, actual=actual, matched=actual == expected,
                                    original_status=result["original_status"],
                                    counterexample=None if expected == actual else candidate))
    return dict(checked=len(reports), failed=sum(not r["matched"] for r in reports), reports=reports)


if __name__ == "__main__":
    report = run()
    print(json.dumps(report, indent=2))
    raise SystemExit(int(bool(report["failed"])))
