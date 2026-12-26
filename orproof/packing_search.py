"""Propose integer points or global triangle certificates. All proposals are untrusted."""
import argparse
from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path
from time import perf_counter

from orproof import packing, packing_proposal, sparse_bytes


def separate(rows, terms, rhs, bounds, x, existing, limit, batch):
    """A violated triple needs positive mass in all three pairwise overlaps.

    Enumerate triangles on the *fractional* support, but always restore every
    original column (including zero-valued ones) before emitting the cut.
    """
    owners = defaultdict(list)
    for r, kind in rows.items():
        if (kind in ("L", "E") and rhs.get(r) == 1 and
                all(a == 1 and bounds[j][0] == 0 for j, a in terms[r].items())):
            for j in terms[r]:
                if 1e-8 < x[j] < 1-1e-8:
                    owners[j].append(r)
    edges = defaultdict(dict)
    for j, names in owners.items():
        for a, b in combinations(names, 2):
            mass = edges[a].get(b, 0.0) + x[j]
            edges[a][b] = edges[b][a] = mass
    # Low-degree vertices first, so dense overlap graphs have smaller suffixes.
    order = sorted(edges, key=lambda a: (len(edges[a]), a))
    rank = {r: i for i, r in enumerate(order)}
    forward = {r: {s for s in edges[r] if rank[r] < rank[s]} for r in order}
    proposed = {}
    seen = screened = 0
    for a in order:
        left = terms[a].keys()
        for b in sorted(forward[a]):
            right = terms[b].keys()
            shared = None
            for c in sorted(forward[a] & forward[b]):
                # Sum of the three overlap masses overcounts columns in all
                # three rows. This is an upper estimate for ranking only.
                screened += 1
                if edges[a][b]+edges[b][c]+edges[a][c] <= 1+1e-7:
                    continue
                if shared is None:
                    shared = left & right
                other = terms[c].keys()
                if not shared-other or not (left & other)-right or not (right & other)-left:
                    continue
                support = tuple(sorted(shared | (left & other) | (right & other)))
                if support in existing or support in proposed:
                    continue
                seen += 1
                violation = sum(x[j] for j in support)-1
                if violation > 1e-7:
                    proposed[support] = (float(violation), (a, b, c))
                if seen >= limit:
                    break
            if seen >= limit:
                break
        if seen >= limit:
            break
    best = sorted(proposed, key=lambda s: (-proposed[s][0], s))[:batch]
    return {s: proposed[s][1] for s in best}, dict(screened=screened, examined=seen, violated=len(proposed),
                                                   added=len(best), capped=seen >= limit)


def add_rows(h, items):
    indices, values, offsets, lo, hi = [], [], [], [], []
    for coeffs, lower, upper in items:
        lo.append(lower)
        hi.append(upper)
        offsets.append(len(indices))
        indices.extend(coeffs)
        values.extend(coeffs.values())
    if lo:
        require(h.addRows(len(lo), lo, hi, len(indices), offsets, indices, values))


def require(status):
    import highspy
    if status != highspy.HighsStatus.kOk:
        raise ValueError(f"HiGHS rejected operation: {status}")


def build(data, seed, integer):
    import highspy
    rows, terms, rhs, bounds = data
    obj, = [r for r in rows if rows[r] == "N"]
    names = [r for r in rows if r != obj]
    if any(rows[r] not in ("L", "E", "G") for r in names):
        raise ValueError("unsupported row kind")
    n = len(bounds)
    h = highspy.Highs()
    for k, v in [("output_flag", False), ("threads", 1), ("random_seed", seed)]:
        require(h.setOptionValue(k, v))
    require(h.addVars(n, *zip(*bounds)))
    require(h.changeColsCost(n, list(range(n)), [terms[obj].get(j, 0) for j in range(n)]))
    require(h.changeObjectiveOffset(-rhs.get(obj, 0)))
    if integer:
        require(h.changeColsIntegrality(n, list(range(n)), [1]*n))
    inf = highspy.kHighsInf
    add_rows(h, ((terms[r], -inf if rows[r] == "L" else rhs.get(r, 0),
                  inf if rows[r] == "G" else rhs.get(r, 0)) for r in names))
    return h, names, obj


def lower(raw, data, strategy, seed, deadline, rounds, limit, batch, record):
    import highspy
    rows, terms, rhs, bounds = data
    h, names, obj = build(data, seed, False)
    cuts = {} if strategy == "rows" else packing_proposal.supports(rows, rhs, terms)
    active = {}
    best = None
    for iteration in range(rounds+1):
        if perf_counter() >= deadline:
            break
        add_rows(h, ((dict.fromkeys(s, 1), -highspy.kHighsInf, 1) for s in cuts))
        active.update(cuts)
        require(h.setOptionValue("time_limit", max(0.0, deadline-perf_counter())))
        h.run()
        if h.getModelStatus() != highspy.HighsModelStatus.kOptimal:
            record(dict(stop=str(h.getModelStatus())))
            break
        solution = h.getSolution()
        scale = 10**9
        y = [round(v*scale) for v in solution.row_dual]
        weights = {r: w for r, w in zip(names, y) if w}
        triangles = [[list(t), w] for t, w in zip(active.values(), y[len(names):], strict=True) if w < 0]
        best = dict(model_sha256=packing.digest(raw), scale=scale, weights=weights, triangles=triangles)
        step = dict(iteration=iteration, objective=h.getObjectiveValue(), rows=len(weights),
                    active=len(active), nonzero=len(triangles))
        if iteration == rounds or strategy != "adaptive":
            record(step)
            break
        cuts, stats = separate(rows, terms, rhs, bounds, solution.col_value, active, limit, batch)
        record(dict(step, **stats))
        if not cuts:
            break
    if best is None:
        raise ValueError("no optimal relaxation within budget")
    return best


def write(path, data):
    with path.open("xb") as f:
        f.write(data)


def encoded(doc):
    return (json.dumps(doc, indent=2, allow_nan=False)+"\n").encode()


def local_columns(data, x, objective, iteration, target):
    """Grow a connected set, preferring short constraints and active columns."""
    rows, terms, _, bounds = data
    cost = terms[objective]
    order = sorted((j for j, (lo, hi) in enumerate(bounds) if lo < hi),
                   key=lambda j: (-cost.get(j, 0)*(x[j]-bounds[j][0]), j))
    if not order:
        return set(), []
    penalty = [j for j in order if cost.get(j, 0)*(x[j]-bounds[j][0]) > 0] or order
    seeds = [penalty[(iteration*2+i) % len(penalty)] for i in range(min(2, len(penalty)))]
    adjacent = defaultdict(list)
    for r in rows:
        if r != objective:
            for j in terms[r]:
                adjacent[j].append(r)
    active = set(seeds)
    front = set(seeds)
    visited = set()
    while front and len(active) < target:
        scores = defaultdict(float)
        for j in sorted(front):
            for r in adjacent[j]:
                if r in visited:
                    continue
                visited.add(r)
                for k in terms[r]:
                    if k not in active and bounds[k][0] < bounds[k][1]:
                        scores[k] += (1+int(x[k] != 0))/len(terms[r])
        front = set(sorted(scores, key=lambda k: (-scores[k], k))[:target-len(active)])
        active.update(front)
    return active, seeds


def exact_cost(data, x, obj):
    rows, terms, rhs, bounds = data
    if (len(x) != len(bounds) or any(type(v) is not int or not lo <= v <= hi
                                    for v, (lo, hi) in zip(x, bounds))):
        raise ValueError("candidate domain")
    for r, kind in rows.items():
        residual = sum(a*x[j] for j, a in terms[r].items())-rhs.get(r, 0)
        if (kind in ("L", "E") and residual > 0) or (kind in ("G", "E") and residual < 0):
            raise ValueError("candidate violates "+r)
    return sum(a*x[j] for j, a in terms[obj].items())-rhs.get(obj, 0)


def upper(raw, data, point, cert, strategy, seed, deadline, rounds, record):
    import highspy
    columns, x, _, _, _, _, u, _ = sparse_bytes.prepare(raw, point, cert)
    rows, _, _, bounds = data
    obj, = [r for r, kind in rows.items() if kind == "N"]
    if exact_cost(data, x, obj) != u:
        raise ValueError("initial objective")
    local = strategy == "neighborhood"
    count = rounds if local else 1
    for iteration in range(count):
        if perf_counter() >= deadline:
            break
        h, _, _ = build(data, seed, True)
        n = len(x)
        free, seeds = (local_columns(data, x, obj, iteration, 800*(iteration+1))
                       if local else (set(range(n)), []))
        fixed = [j for j in range(n) if j not in free]
        if fixed:
            values = [x[j] for j in fixed]
            require(h.changeColsBounds(len(fixed), fixed, values, values))
        require(h.setSolution(n, list(range(n)), x))
        seconds = (deadline-perf_counter())/(count-iteration)
        if seconds <= 0:
            break
        require(h.setOptionValue("time_limit", seconds))
        h.run()
        result = h.getSolution()
        step = dict(iteration=iteration, seeds=seeds, scope="local" if local else "global",
                    free=sorted(free) if local else "all", status=str(h.getModelStatus()),
                    previous=u, incumbent=packing.digest(encoded(x)))
        if result.value_valid:
            candidate = [round(v) for v in result.col_value]
            if any(candidate[j] != x[j] for j in fixed):
                raise ValueError("fixed column changed")
            value = exact_cost(data, candidate, obj)
            step["candidate"] = value
            if value < u:
                step["changes"] = [[j, candidate[j]] for j in sorted(free) if candidate[j] != x[j]]
                x, u = candidate, value
        record(step)
        if h.getModelStatus() == highspy.HighsModelStatus.kOptimal and not fixed:
            break
    return (f"=obj= {u}\n"+"".join(f"{name} {v}\n" for name, v in zip(columns, x, strict=True))).encode()


def main():
    import highspy
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("model", type=Path)
    p.add_argument("point", type=Path)
    p.add_argument("certificate", type=Path)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--strategy", choices=("rows", "static", "adaptive", "direct", "neighborhood"), required=True)
    p.add_argument("--seed", type=int, default=17)
    p.add_argument("--seconds", type=int, default=240)
    p.add_argument("--rounds", type=int, default=5)
    p.add_argument("--limit", type=int, default=30000)
    p.add_argument("--batch", type=int, default=2000)
    args = p.parse_args()
    if min(args.limit, args.batch, args.seconds, args.rounds) < 1:
        p.error("positive budgets required")
    start = perf_counter()
    out = args.out
    out.mkdir(parents=True, exist_ok=False)
    raw, point, cert = [packing.read(f) for f in (args.model, args.point, args.certificate)]
    packing.encode(cert, raw)
    meta = dict(model=packing.digest(raw), point=packing.digest(point), certificate=packing.digest(cert),
                program=packing.digest(Path(__file__).read_bytes()), highs=highspy.Highs().version(),
                strategy=args.strategy, seed=args.seed, seconds=args.seconds, rounds=args.rounds,
                limit=args.limit, batch=args.batch, threads=1)
    write(out/"input.json", encoded(meta))

    def record(event):
        line = json.dumps(dict(event, seconds=perf_counter()-start), allow_nan=False)
        with (out/"trace.jsonl").open("a", encoding="utf8") as stream:
            print(line, file=stream)
        print({k: v for k, v in event.items() if k not in ("free", "changes")}, flush=True)

    data = packing_proposal.parse(raw)
    if args.strategy in ("direct", "neighborhood"):
        point = upper(raw, data, point, cert, args.strategy, args.seed, start+args.seconds, args.rounds, record)
    else:
        cert = encoded(lower(raw, data, args.strategy, args.seed, start+args.seconds, args.rounds,
                             args.limit, args.batch, record))
    write(out/"point.sol", point)
    write(out/"dual.json", cert)
    _, _, _, scale, numerator, z, u, _ = sparse_bytes.prepare(raw, point, cert)
    record(dict(proposed_lower=z, claimed_upper=u, numerator=numerator, scale=scale))
    result = packing.check(raw, point, cert)
    if (result["lower"], result["upper"]) != (z, u):
        raise ValueError("disagreement between proposal and runtime check")
    write(out/"runtime.json", encoded(dict(result, seconds=perf_counter()-start)))
    print(result, flush=True)


if __name__ == "__main__":
    main()
