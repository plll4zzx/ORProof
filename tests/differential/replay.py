"""Executable comparison records. Run with python -m tests.differential.replay."""
from itertools import product
import json
from pathlib import Path

from core.math import Diagnostic, SEMANTICS, load
from core.problem import declare
from legacy.orproof_core.model import Model, interval, possible

ROOT = Path(__file__).resolve().parents[2]
OLD = ROOT / "legacy/models"


def reference(model, point):
    box = {k: (value, value) for k, value in point.items()}
    if box.keys() != model.box.keys() or not all(
            model.box[k][0] <= x <= model.box[k][1] for k, x in point.items()):
        raise ValueError("legacy domain mismatch")
    checks = [possible(rule, box) for rule in model.rules]
    low, high = interval(model.obj, box)
    if low != high:
        raise ValueError("point must have singleton objective interval")
    cost = model.sign * low
    if all(checks) and model.value(point) * model.sign != cost:
        raise ValueError("inconsistent legacy evaluation")
    return dict(direction=model.scope.direction, feasible=all(checks),
                constraints=checks, objective=cost)


def compare(instance, old, name, vector, independent):
    point = {name: list(vector)}
    flat = {f"{name}[{i}]": v for i, v in enumerate(vector)}
    expected = reference(old, flat)
    try:
        result = instance.evaluate(point)
        actual = dict(direction=result.direction, feasible=result.feasible,
                      constraints=list(result.constraints), objective=result.objective)
        error = None
        for field in expected:
            if not expected[field] == actual[field] == independent[field]:
                error = dict(code="E_DIFFERENCE", path="/" + field)
                break
    except Diagnostic as exc:
        actual, error = None, exc.record()
    return dict(point=point, expected=expected, actual=actual, independent=independent,
                diagnostic=error)


def scheduling():
    problem = declare(load(ROOT / "examples/two_machines.json"))
    original = (OLD / "two_machines.orp").read_text(encoding="utf-8")
    for source in ("three_jobs.json", "five_jobs.json"):
        data = load(OLD / source)
        old = Model(original, data)
        instance = problem.bind(data)
        rows = []
        for m in product([0, 1], repeat=data["n"]):
            loads = [0, 0]
            for machine, duration in zip(m, data["p"]):
                loads[machine] += duration
            independent = dict(direction="minimize", feasible=True, constraints=[], objective=max(loads))
            rows.append(compare(instance, old, "m", m, independent))
        yield dict(source=source, problem=problem.id, instance=instance.id, legacy=old.scope.instance,
                   data=data, rows=rows)


def run():
    cases = list(scheduling())
    failed = sum(row["diagnostic"] is not None for c in cases for row in c["rows"])
    return dict(semantics=SEMANTICS, cases=cases, failed=failed)


if __name__ == "__main__":
    report = run()
    print(json.dumps(report, indent=2))
    raise SystemExit(int(bool(report["failed"])))
