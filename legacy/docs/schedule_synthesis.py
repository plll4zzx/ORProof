"""Compatibility demo. Search and execution use the ORProof 0.2 library."""

import argparse
import json
from fractions import Fraction as F
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from orproof_core.scheduling import within
from orproof_core.synthesis import synthesize


def check_steps(contract):
    import z3

    rho, t = contract
    B, a, b, p = z3.Ints("B a b p")

    def check(name, pre, post):
        s = z3.Solver()
        s.add(pre, z3.Not(post))
        result = s.check()
        if result != z3.unsat:
            raise AssertionError((name, s.model() if result == z3.sat else s.reason_unknown()))
        print(name, "valid")

    def capped(x, y):
        return z3.And(within(x, B, rho), within(y, B, rho))

    def anchor(x, y):
        return z3.Not(within(z3.If(x >= y, x, y), B, t))

    pre = z3.And(a >= 0, b >= 0, p >= 0, p <= B, a + b + p <= 2 * B, capped(a, b))
    first = z3.And(a == 0, b == 0)
    small = within(p, B, t)
    permitted = z3.Or(first, small, anchor(a, b))
    check("init", B >= 0, capped(0, 0))
    check("enabled", z3.And(pre, permitted), z3.Or(within(a + p, B, rho), within(b + p, B, rho)))
    # a, b now represent the costs of two complete feasible schedules.
    chosen = z3.If(within(a, B, rho), a, b)
    check("fallback", within(b, B, rho), z3.And(chosen <= a, within(chosen, B, rho)))
    for i, (x, y, changed) in enumerate(((a + p, b, a + p), (a, b + p, b + p))):
        check(
            f"place.{i}",
            z3.And(pre, permitted, within(changed, B, rho)),
            z3.And(
                capped(x, y),
                x + y == a + b + p,
                z3.Implies(z3.Or(anchor(a, b), z3.Not(small)), anchor(x, y)),
            ),
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target", default="minimize", help="maximum C/B, e.g. 4/3")
    parser.add_argument("--check", action="store_true", help="also check local steps with Z3")
    args = parser.parse_args()
    task = json.loads((ROOT / "tasks/schedule.json").read_text(encoding="utf8"))
    task["contract"]["rho"] = args.target
    report = synthesize(task)
    if "selected" not in report:
        parser.error(str(report.get("counterexample", report["reason"])))
    choice = report["selected"]
    print("rho =", choice["rho"], "threshold =", choice["threshold"])
    if args.check:
        check_steps((F(choice["rho"]), F(choice["threshold"])))
    for entry in report["search"]["candidates"]:
        policy = entry["policy"]
        print(policy["pivot"], policy["preference"], entry["score"])
    print("selected:", choice)
    print("held out:", report["held_out"])
    task["contract"]["nonworse"] = True
    task["axes"] = {k: [choice[k]] for k in ("pivot", "preference")}
    print("guarded:", synthesize(task)["held_out"])
