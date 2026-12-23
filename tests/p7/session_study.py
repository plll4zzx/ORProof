"""Public development study. Enumerate all three-vertex graphs under two weight profiles."""
from itertools import combinations, product
import json

from core.math import identity, load
from frontends import research_session as session
from tests.p7.unweighted import PIN, ROOT


def cases():
    pairs = list(combinations(range(3), 2))
    for weights in ([1, 1, 1], [1, 2, 3]):
        for mask in product((0, 1), repeat=len(pairs)):
            yield dict(weights=weights, edges=[list(edge) for edge, keep in zip(pairs, mask) if keep])


def main():
    goal = load(ROOT/"examples/research/goal.json")
    for data in cases():
        try:
            result = session.run(data, goal, baseline=PIN, budget=24)
        except session.Diagnostic as exc:
            print(json.dumps(dict(problem=data, diagnostic=exc.record())), flush=True)
            continue
        seed = result["seed"]
        print(json.dumps(dict(problem=data, digest=identity(session.SCHEMA, result),
                              initial=seed and seed["cost"], final=result["cost"],
                              spent=result["spent"], stop=result["stop"],
                              trials=[row["status"] for row in result["attempts"]])), flush=True)


if __name__ == "__main__":
    main()
