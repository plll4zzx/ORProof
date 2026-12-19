"""Expand a selected 0.2 policy into an ordinary editable 0.3 algorithm."""
from .ir import ALGORITHM
from .scheduling import Policy


def schedule_program(spec):
    return expand(Policy.parse(spec))


def expand(policy):
    """Lower a typed policy, including unproved trials used for counterexample search."""
    demand = "p[j]" if policy.job_factor == 1 else f"{policy.job_factor} * p[j]"
    a, b = policy.threshold.numerator, policy.threshold.denominator
    u, v = policy.rho.numerator, policy.rho.denominator
    # Scan once for a pivot, then visit it first and keep all other IDs stable.
    tie = "p[i] > p[pivot]" if policy.pivot == "largest" else f"{b} * p[pivot] <= {a} * B"
    state = {"i": 0, "pivot": 0, "h": "[0, 0]", "plan": "fill(n, 0)"}
    scan = []
    update = {"pivot": f"i if {b} * p[i] > {a} * B and {tie} else pivot", "i": "i + 1"}
    place = []
    ensures = {"quality": f"{v} * cost <= {u} * B"}

    if policy.nonworse:
        state.update(base="[0, 0]", original="fill(n, 0)")
        scan.append({"let": "side", "value": "0 if base[0] <= base[1] else 1"})
        update.update(base="put(base, side, base[side] + p[i])", original="put(original, i, side)")
        place.append(
            {
                "if": f"{v} * max(base[0], base[1]) <= {u} * B",
                "then": [{"return": "original"}],
                "else": [],
            }
        )
        ensures["nonworse"] = "cost <= max(base[0], base[1])"

    scan.append({"update": update})
    place.extend(
        [
            {"let": "k", "value": "i - n"},
            {"let": "j", "value": "pivot if k == 0 else (k - 1 if k <= pivot else k)"},
            {
                "choose": "machine",
                "in": [0, 1],
                "where": f"{v} * (h[machine] + {demand}) <= {u} * B",
                "prefer": "h[machine]" if policy.preference == "light" else "-h[machine]",
            },
            {
                "update": {
                    "h": "put(h, machine, h[machine] + p[j])",
                    "plan": "put(plan, j, machine)",
                    "i": "i + 1",
                }
            },
        ]
    )
    return {
        "schema": ALGORITHM,
        "name": "SynthesizedPlace",
        "facts": ["workload"],
        "state": state,
        "while": "i < 2 * n",
        "invariant": {
            "cursor": "0 <= i and i <= 2 * n",
            "pivot_index": "n == 0 or (0 <= pivot and pivot < n)",
            "cap": f"{v} * max(h[0], h[1]) <= {u} * B",
            "assignment": "between(plan, 0, 1) and h[1] == dot(p, plan)",
        },
        "decreases": "2 * n - i",
        "body": [{"if": "i < n", "then": scan, "else": place}],
        "return": "plan",
        "ensures": ensures,
    }
