"""Independent P7 calibration. Only Python integers, bit sets and Cartesian products."""
from itertools import combinations, product
import json


def graphs(stop):
    for n in range(stop+1):
        pairs = tuple(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            yield n, tuple(e for i, e in enumerate(pairs) if mask & (1 << i))


def covers(n, edges):
    return [bits for bits in range(1 << n)
            if all(bits & ((1 << u) | (1 << v)) for u, v in edges)]


def matching(edges, used=0, path=()):
    choices = [(j, (1 << u) | (1 << v)) for j, (u, v) in enumerate(edges)
               if not (used & ((1 << u) | (1 << v)))]
    if not choices:
        yield path, used
    for j, endpoints in choices:
        yield from matching(edges, used | endpoints, (*path, j))


def cost(weights, bits):
    return sum(w for i, w in enumerate(weights) if bits & (1 << i))


def dual_paths(edges, weights, optimum, dual, chosen=0):
    slack = [w - sum(y for e, y in zip(edges, dual) if i in e) for i, w in enumerate(weights)]
    if any(r < 0 or (chosen & (1 << i) and r) for i, r in enumerate(slack)):
        raise ValueError("infeasible or non-tight vertex")
    count = 0
    for j, (u, v) in enumerate(edges):
        if chosen & ((1 << u) | (1 << v)):
            continue
        delta = min(slack[u], slack[v])
        after = dual.copy()
        after[j] += delta
        added = sum(1 << i for i in (u, v) if slack[i] == delta)
        count += dual_paths(edges, weights, optimum, after, chosen | added)
    if not count and not cost(weights, chosen) <= 2*sum(dual) <= 2*optimum:
        raise ValueError("dual bound")
    return count or 1


def calibrate():
    total = traces = different = 0
    for n, edges in graphs(5):
        feasible = covers(n, edges)
        optimum = min(bin(bits).count("1") for bits in feasible)
        counts = set()
        for _, result in matching(edges):
            count = bin(result).count("1")
            if result not in feasible or count > 2*optimum:
                raise ValueError("matching guarantee")
            counts.add(count)
            traces += 1
        total += 1
        different += len(counts) > 1

    instances = paths = grid = 0
    for n, edges in graphs(4):
        feasible = covers(n, edges)
        fractions = [x for x in product(range(3), repeat=n) if all(x[u]+x[v] >= 2 for u, v in edges)]
        for weights in product((0, 1, 3), repeat=n):
            instances += 1
            optimum = min(cost(weights, bits) for bits in feasible)
            paths += dual_paths(edges, weights, optimum, [0]*len(edges))
            for x in fractions:
                rounded = sum(1 << i for i, value in enumerate(x) if value >= 1)
                twice = sum(w*t for w, t in zip(weights, x))
                if rounded not in feasible or cost(weights, rounded) > twice:
                    raise ValueError("rounding guarantee")
                grid += 1
    return dict(unweighted=dict(graphs=total, paths=traces, strategy_sensitive=different),
                weighted=dict(instances=instances, paths=paths, grid=grid),
                scope="independent_finite_reference", family="open")


if __name__ == "__main__":
    print(json.dumps(calibrate(), indent=2))
