"""Public B05 experiment: opening decisions, exact transshipment and replayable bounds."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from math import lcm
from pathlib import Path
import re
import sys

from checks.freeze import verify as audit
from core.math import canonical, identity, load
from core.problem import declare
from library.flow import Arc, Network, solve, verify
from tests.p7.evidence import compare, require
from tests.p7.unweighted import PIN, ROOT

FOLDER = ROOT/"examples/p7/facility"
PROBLEM = declare(load(FOLDER/"model.json"))
MANIFEST = load(FOLDER/"cap41.json")


def parse(raw):
    """Numeric CAP format, with customer-major whole-demand costs."""
    tokens = raw.decode("ascii").split()
    require(len(tokens) >= 2 and all(re.fullmatch(r"[0-9]{1,10}", x) for x in tokens[:2]),
            "/dimensions", "positive integer dimensions")
    m,n = map(int, tokens[:2])
    require(0 < m <= 128 and 0 < n <= 2048 and m*n <= 65536 and len(tokens) == 2+2*m+n*(m+1),
            "/dimensions", "unsupported size or wrong field count")

    def number(k, integral=False):
        token = tokens[k]
        require(re.fullmatch(r"[0-9]{1,12}(?:\.[0-9]{0,12})?|\.[0-9]{1,12}", token),
                f"/tokens/{k}", "numeric CAP field")
        v = Fraction(token)
        if integral:
            require(v.denominator == 1 and v > 0, f"/tokens/{k}", "positive integral quantity")
            return int(v)
        return v

    caps = [number(2+2*i, True) for i in range(m)]
    fixed = [number(3+2*i) for i in range(m)]
    demands, rates = [], []
    for j in range(n):
        k = 2+2*m+j*(m+1)
        demands.append(number(k, True))
        rates.extend(number(k+1+i)/demands[-1] for i in range(m))
    values = dict(m=m, n=n, size=m*n, capacity=caps, fixed=canonical(fixed),
                  demand=demands, rate=canonical(rates))
    return PROBLEM.bind(values)


def network(instance, path):
    """Fixed-open fees are offsets. Free sites charge the proportional relaxation."""
    data = dict(instance.parameters)
    m,n = data["m"],data["n"]
    fixed, cap, demand = data["fixed"], data["capacity"], data["demand"]
    assigned = dict(path)
    require(len(assigned) == len(path) and all(type(i) is int and 0 <= i < m and
            type(b) is int and b in (0,1) for i,b in path), "/region", "invalid branch")
    offset = sum((fixed[i] for i,b in path if b), Fraction(0))
    fees = [fixed[i]/cap[i] if i not in assigned else Fraction(0) for i in range(m)]
    costs = [*fees, *data["rate"]]
    scale = 1
    for c in costs:
        scale = lcm(scale, c.denominator)
        require(scale.bit_length() <= 4096, "/scale", "cost scale exceeds 4096 bits")
    amounts = [int(v*scale) for v in costs]
    arcs = [Arc(0, 1+i, 0, cap[i]*assigned.get(i, 1), amounts[i]) for i in range(m)]
    arcs.extend(Arc(1+i, 1+m+j, 0, demand[j], amounts[m+j*m+i]) for j in range(n) for i in range(m))
    supply = (sum(demand),)+(0,)*m+tuple(-v for v in demand)
    return Network(supply, tuple(arcs)), scale, offset


def recover(instance, path, net, scale, offset, certificate, *, rule="max_loss"):
    proof = verify(net, certificate)
    if proof["status"] == "infeasible":
        return dict(lower=None, upper=None, point=None, split=None, proof=proof)
    data = dict(instance.parameters)
    m = data["m"]
    x = certificate["flow"]
    assigned = dict(path)
    point = dict(active=[assigned.get(i, int(x[i] > 0)) for i in range(m)], ship=list(x[m:]))
    result = instance.evaluate(point)
    lower = offset+Fraction(proof["value"], scale)
    gaps = {i: data["fixed"][i]*(data["capacity"][i]-x[i])/data["capacity"][i]
            for i in range(m) if i not in assigned and x[i] > 0}
    require(result.feasible and result.objective == lower+sum(gaps.values()),
            "/recovery", "original decision or fixed fee mismatch")
    positive = [i for i in gaps if gaps[i] > 0]
    split = None
    if positive:
        split = min(positive) if rule == "index" else min(positive, key=lambda i: (-gaps[i], i))
    return dict(lower=lower, upper=result.objective, point=point, split=split, proof=proof)


def study(raw, splits, saved=None, *, rule=None):
    """Only a complete pair of children can replace a parent's lower bound."""
    require(type(splits) is int and 0 <= splits <= 1024, "/budget", "invalid split limit")
    require(rule in (None, "index", "max_loss"), "/rule", "unknown branching policy")
    instance = parse(raw)
    nodes, frontier = [], {}
    digest = sha256(raw).hexdigest()
    scope = dict(problem=PROBLEM.id, instance=instance.id, input_sha256=digest, max_splits=splits,
                 actions="binary_opening", shipments="splittable_integer", ratio=[2,1])
    # Historical cap41 reports only used max_loss and predate the paired protocol.
    if rule is not None:
        scope["branch_rule"] = rule
    if saved is not None:
        require(type(saved) is dict and type(saved.get("nodes")) is list, "/report", "missing nodes")
        compare(saved.get("scope"), scope, "/scope")

    def add(path):
        net, scale, offset = network(instance, path)
        index = len(nodes)
        if saved is None:
            certificate = solve(net)
        else:
            require(index < len(saved["nodes"]), f"/nodes/{index}", "missing covered region")
            entry = saved["nodes"][index]
            require(type(entry) is dict, f"/nodes/{index}", "missing region evidence")
            certificate = entry.get("certificate")
        checked = recover(instance, path, net, scale, offset, certificate, rule=rule or "max_loss")
        if checked["lower"] is not None:
            frontier[index] = checked
        nodes.append(dict(path=[list(v) for v in path], scale=scale, offset=canonical(offset),
                          certificate=certificate, lower=canonical(checked["lower"]),
                          upper=canonical(checked["upper"]), split=checked["split"],
                          decision=identity("facility-point", checked["point"])))
        return checked

    best = add(())
    for _ in range(splits):
        if not frontier:
            break
        i = min(frontier, key=lambda k:(frontier[k]["lower"], k))
        leaf = frontier[i]
        if leaf["lower"] >= best["upper"]:
            break
        require(leaf["split"] is not None, "/branch", "missing free site")
        path = tuple(tuple(v) for v in nodes[i]["path"])
        children = [add(path+((leaf["split"], b),)) for b in (0,1)]
        for child in children:
            if child["upper"] is not None and child["upper"] < best["upper"]:
                best = child
        del frontier[i]
    lower = min((v["lower"] for v in frontier.values()), default=None)
    upper = best["upper"]
    require((lower is None and upper is None) or (lower is not None and upper is not None and
            0 <= lower <= upper), "/bounds", "inconsistent cover")
    status = ("infeasible" if lower is None else "optimal" if upper == lower else
              "within_bound" if upper <= 2*lower else "open")
    report = dict(schema="orproof.facility-flow.v1", scope=scope, nodes=nodes, leaves=sorted(frontier),
                  decision=best["point"], lower=canonical(lower), upper=canonical(upper), status=status,
                  proof="exact_flow_and_region_replay", family="open", lean="not_checked")
    if saved is not None:
        compare(saved, report, "/report")
    return report


def cap41(raw, saved=None, *, extended=False):
    require(sha256(raw).hexdigest() == MANIFEST["sha256"], "/data", "cap41 byte digest mismatch")
    require((MANIFEST["target_ratio"], MANIFEST["max_splits"]) == ([2,1], 15),
            "/manifest", "changed primary protocol")
    before = audit(expect=PIN)
    require(before["status"] == "unchanged", "/source", "core drift")
    report = study(raw, 255 if extended else MANIFEST["max_splits"], saved)
    require(before["current"] == audit(expect=PIN)["current"], "/source", "source changed during run")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--replay", type=Path)
    parser.add_argument("--extended", action="store_true", help="separate follow-up with 255 splits")
    args = parser.parse_args()
    try:
        saved = load(args.replay) if args.replay else None
        if args.replay:
            require(type(saved) is dict, "/report", "expected archived evidence")
        result = cap41(args.input.read_bytes(), saved, extended=args.extended)
        print(json.dumps(result, sort_keys=True, separators=(",", ":")))
        sys.exit(int(result["status"] == "open"))
    except (ValueError, OSError) as exc:
        print(json.dumps(dict(status="rejected", reason=str(exc))))
        sys.exit(2)
