"""Executable comparison records. Run with python -m tests.differential.replay."""
from itertools import product
import json
from pathlib import Path

from core.math import Diagnostic, SEMANTICS, load
from core.problem import declare
from frontends import bind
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


def observe(instance, point):
    result = instance.evaluate(point)
    return dict(direction=result.direction, feasible=result.feasible,
                constraints=list(result.constraints), objective=result.objective)


def compare(instance, old, adapted, name, vector, independent):
    point = {name: list(vector)}
    flat = {f"{name}[{i}]": v for i, v in enumerate(vector)}
    expected = reference(old, flat) if old else independent
    via_adapter = None
    try:
        actual = observe(instance, point)
        if adapted:
            via_adapter = observe(adapted, point)
        error = None
        for field in expected:
            if (not expected[field] == actual[field] == independent[field]
                    or (adapted and via_adapter[field] != expected[field])):
                error = dict(code="E_DIFFERENCE", path="/" + field)
                break
    except Diagnostic as exc:
        actual, error = None, exc.record()
    return dict(point=point, expected=expected, actual=actual, independent=independent, adapter=via_adapter,
                diagnostic=error)


def scheduling():
    problem = declare(load(ROOT / "examples/two_machines.json"))
    original = (OLD / "two_machines.orp").read_text(encoding="utf-8")
    for source in ("three_jobs.json", "five_jobs.json"):
        data = load(OLD / source)
        old = Model(original, data)
        adapted = bind(OLD / "two_machines.orp", data, "legacy.v04")
        instance = problem.bind(data)
        rows = []
        for m in product([0, 1], repeat=data["n"]):
            loads = [0, 0]
            for machine, duration in zip(m, data["p"]):
                loads[machine] += duration
            independent = dict(direction="minimize", feasible=True, constraints=[], objective=max(loads))
            rows.append(compare(instance, old, adapted, "m", m, independent))
        yield dict(source=source, problem=problem.id, instance=instance.id, legacy=old.scope.instance,
                   data=data, rows=rows)


def knapsack():
    problem = declare(load(ROOT / "examples/knapsack.json"))
    source = OLD / "knapsack.orp"
    for label, data in [
        ("items.json", load(ROOT / "examples/items.json")),
        ("empty", dict(n=0, w=[], v=[], capacity=1)),
        ("zero-capacity", dict(n=2, w=[1, 2], v=[5, 7], capacity=0)),
        ("zero-weight", dict(n=3, w=[0, 0, 2], v=[5, -1, 8], capacity=0)),
    ]:
        baseline = label == "items.json"
        old = Model(source.read_text(encoding="utf-8")) if baseline else None
        adapted = bind(source, {}, "legacy.v04") if baseline else None
        instance = problem.bind(data)
        rows = []
        for x in product([0, 1], repeat=data["n"]):
            chosen = [j for j, take in enumerate(x) if take]
            fits = sum(data["w"][j] for j in chosen) <= data["capacity"]
            value = sum(data["v"][j] for j in chosen)
            independent = dict(direction="maximize", feasible=fits, constraints=[fits], objective=value)
            rows.append(compare(instance, old, adapted, "x", x, independent))
        yield dict(source=label, problem=problem.id, instance=instance.id,
                   legacy=old.scope.instance if old else None, data=data, rows=rows)


def negative_cases():
    problem = declare(load(ROOT / "examples/two_machines.json"))
    for data, point, code, path in [
        (dict(n=3, p=[2, 2]), None, "E_SHAPE", "/data/p"),
        (dict(n=1, p=[True]), None, "E_TYPE", "/data/p/0"),
        (dict(n=1, p=[2]), dict(m=[2]), "E_DOMAIN", "/point/m/0"),
    ]:
        actual = None
        instance = None
        try:
            instance = problem.bind(data)
            if point is not None:
                instance.evaluate(point)
        except Diagnostic as exc:
            actual = exc.record()
        yield dict(problem=problem.id, instance=instance.id if instance else None, data=data,
                   point=point, expected=dict(code=code, path=path), actual=actual,
                   matched=bool(actual and actual["code"] == code and actual["path"] == path))


def run():
    cases = [*scheduling(), *knapsack()]
    invalid = list(negative_cases())
    failed = sum(row["diagnostic"] is not None for c in cases for row in c["rows"])
    failed += sum(not row["matched"] for row in invalid)
    return dict(semantics=SEMANTICS, cases=cases, invalid=invalid, failed=failed)


if __name__ == "__main__":
    report = run()
    print(json.dumps(report, indent=2))
    raise SystemExit(int(bool(report["failed"])))
