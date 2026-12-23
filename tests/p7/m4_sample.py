"""Development stress sample only. Draw the seed after the policy has been frozen."""
import argparse
from pathlib import Path
from random import Random
from secrets import token_hex

from core.math import identity
from tests.p7.m4_transfer import manifest, matrix


def sample(seed, n):
    rng = Random(f"{seed}.{n}")
    variables = [dict(name=f"x{i}", lo=0, hi=1) for i in range(n)]
    costs = [rng.randint(1, 9) for _ in variables]
    rows = []
    for i in range(n):
        # A cycle of pair demands plus random extra terms. No optimization or
        # feasibility oracle runs during selection.
        a = [rng.randrange(3) if rng.random() < 0.35 else 0 for _ in variables]
        a[i] = rng.randint(1, 3)
        a[(i+1) % n] = rng.randint(1, 3)
        rows.append(dict(rule=f"d{i}", coefficients=a, sense="ge", rhs=rng.randint(1, sum(a))))
    model = dict(schema="orproof.fixed.v1", unit="cost", quantifier="fixed_all", coverage="complete",
                 guarantee="feasible", variables=variables, scenarios=[dict(name="requirements", rows=rows)],
                 direction="minimize", objective=costs, constant=0)
    return dict(model=model, ratio=1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--seed")
    args = parser.parse_args()
    matrix.check(identity("m4.plan", manifest()) == args.plan, "wrong plan before sampling")
    args.output.mkdir(parents=True, exist_ok=False)
    seed = args.seed or token_hex(16)
    matrix.save(args.output/"draw.json", dict(plan=args.plan, seed=seed, classification="development"))
    for n in (3, 4, 5):
        matrix.save(args.output/f"task{n}.json", sample(seed, n))


if __name__ == "__main__":
    main()
