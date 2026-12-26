"""Search for half-integral cuts. Emit dependencies, never solver verdicts."""
import argparse
from collections import Counter
import json
from pathlib import Path
import random
from time import perf_counter

from orproof import packing, packing_proposal, rounding
from tests.p7.packing_search import add_rows, build, encoded, write


def aggregate(rows, sources):
    coeff = Counter()
    rhs = 0
    for i in sources:
        terms, b = rows[i]
        coeff.update(terms)
        rhs += b
    return coeff, rhs


def derive(rows, sources, upper, bounds):
    """Add one box inequality for each odd coefficient before dividing by two."""
    coeff, b = aggregate(rows, sources)
    for j, a in coeff.items():
        if a % 2:
            if j in upper:
                coeff[j] += 1
                b += bounds[j][1]
            else:
                coeff[j] -= 1
                b -= bounds[j][0]
    return {j: a//2 for j, a in coeff.items() if a}, b//2


def tight_groups(rows, bounds, x, seed, passes):
    """Eliminate fractional columns modulo two on tight rows only."""
    at_hi = {j for j, (_, hi) in enumerate(bounds) if abs(x[j]-hi) < 1e-7}
    inside = {j for j, (lo, _) in enumerate(bounds) if j not in at_hi and x[j]-lo > 1e-7}
    basis = {j: 1 << k for k, j in enumerate(sorted(inside))}
    selected = []
    for i, (row, rhs) in enumerate(rows):
        if abs(sum(x[j]*a for j, a in row.items())-rhs) > 1e-7:
            continue
        mask = 0
        for j, a in row.items():
            if a % 2:
                if j in inside:
                    mask ^= basis[j]
                else:
                    rhs -= bounds[j][j in at_hi]
        if mask:
            selected.append((mask, rhs % 2, i))
    rng = random.Random(seed)
    selected.sort(key=lambda t: t[0].bit_count())
    used = set()
    for step in range(passes):
        if step:
            rng.shuffle(selected)
        pivots = {}
        for mask, odd, i in selected:
            ids = {i}
            while mask:
                j = mask.bit_length() if step % 2 == 0 else (mask & -mask).bit_length()
                if j not in pivots:
                    pivots[j] = (mask, odd, ids)
                    break
                m, o, indices = pivots[j]
                mask ^= m
                odd ^= o
                ids ^= indices
            if not mask and odd and len(ids) <= 64:
                key = tuple(sorted(ids))
                if key not in used:
                    used.add(key)
                    coeff, _ = aggregate(rows, key)
                    yield list(key), sorted(j for j, a in coeff.items() if a % 2 and j in at_hi)


def propose(raw, seed, rounds, seconds, out):
    import highspy
    start = perf_counter()
    data = packing_proposal.parse(raw)
    kinds, terms, rhs, bounds = data
    h, names, _ = build(data, seed, False)
    positions = {r: i for i, r in enumerate(names)}
    signs = [-1 if kinds[r] == "G" else 1 for r in names]
    rows = [({j: a*s for j, a in terms[r].items()}, s*rhs.get(r, 0))
            for r, s in zip(names, signs)]
    derivations = []
    for triple in packing_proposal.supports(kinds, rhs, terms).values():
        ids = [positions[r] for r in triple]
        rows.append(derive(rows, ids, set(), bounds))
        derivations.append([ids, []])
    best = None
    seen = set()
    for step in range(rounds+1):
        pending = rows[h.getNumRow():]
        add_rows(h, ((r, -highspy.kHighsInf, b) for r, b in pending))
        remaining = seconds-(perf_counter()-start)
        if remaining <= 0:
            break
        h.setOptionValue("time_limit", remaining)
        h.run()
        if h.getModelStatus() != highspy.HighsModelStatus.kOptimal:
            print("stop", h.getModelStatus(), flush=True)
            break
        sol = h.getSolution()
        scale = 10**9
        dual = {i: round(-w*(signs[i] if i < len(names) else 1)*scale)
                for i, w in enumerate(sol.row_dual) if round(w*scale)}
        # Keep exactly the transitive closure of the weighted derivations.
        needed = set(dual)
        for i in reversed(range(len(names), len(rows))):
            if i in needed:
                needed.update(derivations[i-len(names)][0])
        selected = sorted(i for i in needed if i >= len(names))
        remap = {i: len(names)+k for k, i in enumerate(selected)}
        doc = dict(model=packing.digest(raw), scale=scale, cuts=[], weights=[])
        for i in selected:
            sources, upper = derivations[i-len(names)]
            doc["cuts"].append([[remap.get(j, j) for j in sources], upper])
        doc["weights"] = [[remap.get(i, i), w] for i, w in dual.items()]
        write(out/f"proposal{step}.json", encoded(doc))
        with (out/"trace.jsonl").open("ab") as log:
            log.write((json.dumps(dict(step=step, seconds=perf_counter()-start,
                objective=h.getObjectiveValue(), active=len(derivations), used=len(selected),
                certificate=packing.digest(encoded(doc))), allow_nan=False)+"\n").encode())
        best = step
        print(step, h.getObjectiveValue(), len(derivations), len(selected),
              round(perf_counter()-start, 2), flush=True)
        if step == rounds:
            break
        x = sol.col_value
        found = []
        for ids, upper in tight_groups(rows, bounds, x, seed+step, 6):
            row, b = derive(rows, ids, set(upper), bounds)
            key = tuple(sorted(row.items())), b
            if key in seen or sum(x[j]*a for j, a in row.items()) <= b+1e-7:
                continue
            seen.add(key)
            found.append((len(row), ids, upper, row, b))
        if not found:
            break
        for _, ids, upper, row, b in sorted(found)[:500]:
            derivations.append([ids, upper])
            rows.append((row, b))
    if best is None:
        raise ValueError("no relaxation solved")
    return best


if __name__ == "__main__":
    import highspy
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("model", type=Path)
    p.add_argument("point", type=Path)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--seed", type=int, default=17)
    p.add_argument("--rounds", type=int, default=5)
    p.add_argument("--seconds", type=int, default=240)
    p.add_argument("--kernel", choices=("runtime", "stream"),
                   help="also prove the interval, with runtime or kernel MPS correspondence")
    p.add_argument("--jobs", type=int, choices=range(1,5), default=1)
    args = p.parse_args()
    if args.rounds < 0 or args.seconds <= 0:
        p.error("invalid search budget")
    start = perf_counter()
    args.out.mkdir(parents=True, exist_ok=False)
    raw = packing.read(args.model)
    point = packing.read(args.point)
    sources = [Path(__file__), Path(__file__).with_name("packing_search.py"),
               Path(packing_proposal.__file__), Path(rounding.__file__)]
    if args.kernel:
        from tests.p7 import half_frame
        sources.append(Path(half_frame.__file__))
    inputs = encoded(dict(model=packing.digest(raw), point=packing.digest(point), seed=args.seed,
           rounds=args.rounds, seconds=args.seconds, threads=1, highs=highspy.Highs().version(),
           kernel=args.kernel, jobs=args.jobs,
           program={s.name: packing.digest(s.read_bytes()) for s in sources}))
    write(args.out/"input.json", inputs)
    last = propose(raw, args.seed, args.rounds, args.seconds, args.out)
    trace = (args.out/"trace.jsonl").read_bytes()
    certificate = (args.out/f"proposal{last}.json").read_bytes()
    if packing.digest(certificate) != json.loads(trace.splitlines()[-1])["certificate"]:
        raise ValueError("changed proposal")
    result = rounding.check(raw, point, certificate)
    result.update(input_sha256=packing.digest(inputs), trace_sha256=packing.digest(trace),
                  selected=last, seconds=perf_counter()-start, program_correspondence="open")
    write(args.out/"runtime.json", encoded(result))
    print(result, flush=True)
    if args.kernel:
        report = half_frame.replay(raw,point,certificate,args.out/"proof",args.jobs,args.kernel)
        for name, key in (("model","model_sha256"),("point","candidate_sha256"),
                          ("certificate","certificate_sha256"),("lower","lower"),("upper","upper")):
            if report[name] != result[key]:
                raise ValueError(f"conflicting replay: {name}")
        write(args.out/"joint.json", encoded(dict(
            input=result["input_sha256"], trace=result["trace_sha256"],
            runtime=packing.digest(encoded(result)), proof=packing.digest((args.out/"proof/report.json").read_bytes()),
            lower=report["lower"], upper=report["upper"], status=report["status"],
            original_model_kernel_proof=report["original_model_kernel_proof"],
            seconds=perf_counter()-start, program_correspondence="open")))
        print(report["status"], report["lower"], report["upper"])
