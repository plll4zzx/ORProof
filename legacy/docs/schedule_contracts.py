"""Design experiment for ORProof. Run with Python and z3-solver.

The interpreter and the verification conditions use the same guarded transitions.
Z3 checks local integer arithmetic, not the Python interpreter or the induction.
"""

import argparse
import json
from itertools import product


def moves(rule, a, b, p, bound, twice_ratio):
    """Return (guard, next loads) for each of the two machines."""
    def allows(load, other):
        if rule == "lighter":
            return load <= other
        if rule == "cap":
            return 2 * (load + p) <= twice_ratio * bound
        if rule == "any":
            return True
        raise ValueError(rule)

    return ((allows(a, b), (a + p, b)), (allows(b, a), (a, b + p)))


def run(jobs, preferences, rule="cap", twice_ratio=3):
    if len(jobs) != len(preferences) or any(type(p) is not int or p < 0 for p in jobs):
        raise ValueError("need nonnegative integer jobs and one preference per job")
    bound = max(max(jobs, default=0), (sum(jobs) + 1) // 2)
    loads, assignment = (0, 0), []
    for p, first in zip(jobs, preferences):
        if type(first) is not int or first not in (0, 1):
            raise ValueError("unknown machine")
        choices = moves(rule, *loads, p, bound, twice_ratio)
        for i in (first, 1 - first):
            allowed, after = choices[i]
            if allowed:
                assignment.append(i)
                loads = after
                break
        else:
            return dict(status="stuck", prefix=assignment, loads=loads, next_job=p, B=bound)
    return dict(status="complete", assignment=assignment, loads=loads, cost=max(loads), B=bound)


def obligations(rule, twice_ratio):
    import z3

    a, b, p, B, largest, other = z3.Ints("a b p B largest other")
    results = {}

    def check(name, assumptions, goal):
        solver = z3.Solver()
        solver.add(assumptions, z3.Not(goal))
        status = solver.check()
        if status == z3.unsat:
            results[name] = "valid"
        elif status == z3.sat:
            model = solver.model()
            results[name] = {"countermodel": {d.name(): str(model[d]) for d in model.decls()}}
        else:
            results[name] = {"unknown": solver.reason_unknown()}

    def invariant(x, y):
        return z3.And(x >= 0, y >= 0, x + y <= 2 * B,
                      2 * x <= twice_ratio * B, 2 * y <= twice_ratio * B)

    check("init", B >= 0, invariant(0, 0))
    pre = z3.And(invariant(a, b), 0 <= p, p <= B, a + b + p <= 2 * B)
    choices = moves(rule, a, b, p, B, twice_ratio)
    check("enabled", pre, z3.Or(*(guard for guard, _ in choices)))
    for i, (guard, (x, y)) in enumerate(choices):
        check(f"preserve.{i}", z3.And(pre, guard),
              z3.And(invariant(x, y), x + y == a + b + p))

    # At exit a+b is the total work. Any comparison schedule of cost 'other'
    # covers that work and the largest job. Encode ceiling without division.
    total = a + b
    definition = z3.And(B >= largest, 2 * B >= total,
                        z3.Or(B == largest, 2 * B - 1 <= total))
    check("lower_bound", z3.And(definition, other >= largest, 2 * other >= total),
          B <= other)
    check("quality", z3.And(invariant(a, b), B <= other),
          2 * z3.If(a >= b, a, b) <= twice_ratio * other)
    return results


def exhaustive():
    """Check the interpreter on small inputs, independently of Z3."""
    count = 0
    for size in range(6):
        choices = list(product(range(2), repeat=size))
        for jobs in product(range(4), repeat=size):
            total = sum(jobs)

            def loads(assignment):
                b = sum(p * i for p, i in zip(jobs, assignment))
                return total - b, b

            optimum = min(max(loads(a)) for a in choices)
            for rule in ("lighter", "cap"):
                for pref in choices:
                    result = run(jobs, pref, rule)
                    if not (result["status"] == "complete"
                            and tuple(result["assignment"]) in choices
                            and loads(result["assignment"]) == result["loads"]
                            and max(result["loads"]) == result["cost"]
                            and result["B"] <= optimum <= result["cost"]
                            and 2 * result["cost"] <= 3 * optimum):
                        raise AssertionError((rule, jobs, pref, result, optimum))
                    count += 1
    print("small runs checked:", count)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exhaustive", action="store_true", help="run small cases only, without Z3")
    if parser.parse_args().exhaustive:
        exhaustive()
        raise SystemExit(0)

    for rule, ratio in [("lighter", 3), ("cap", 3), ("any", 3), ("cap", 2)]:
        report = obligations(rule, ratio)
        print(json.dumps(dict(rule=rule, twice_ratio=ratio, goals=report), sort_keys=True))

    jobs = [3, 3, 2, 2, 2]
    preferences = [0, 0, 1, 1, 1]
    for rule in ("lighter", "cap"):
        print(rule, run(jobs, preferences, rule))
    print("any", run([1, 1], [0, 0], "any"))
    print("tight cap", run([1, 1, 2], [0, 1, 0], twice_ratio=2))
