"""Recheck a CAP flow report, then prove the projected opening costs in Lean."""
import argparse
import json
from math import lcm
from pathlib import Path
from subprocess import TimeoutExpired
import sys

from checks.freeze import verify
from core.math import identity, load, scalar
from formal import kernel, vector
from tests.p7.evidence import compare, require
from tests.p7.facility import cap41, parse, study
from tests.p7.unweighted import PIN, ROOT

LIBRARY = ROOT/"library/p7/Opening.lean"


def projection(data, node):
    """Recompute loads from deliveries and shipping cost from original rates."""
    m = data["m"]
    assigned = dict(node["path"])
    flow = node["certificate"]["flow"]
    cap, fixed, rates = data["capacity"], data["fixed"], data["rate"]
    shipment = flow[m:]
    shipping = sum(x*r for x,r in zip(shipment, rates))
    unit = lcm(node["scale"], *(f.denominator for f in fixed))

    def amount(value):
        v = value * unit
        require(v.denominator == 1 and v >= 0, "/unit", "inexact scale")
        return int(v)

    sites, active = [], []
    for i in range(m):
        used = sum(shipment[i::m])
        require(used == flow[i], "/load", "delivery total differs from source flow")
        mode = {0:"closed", 1:"forced", None:"free"}[assigned.get(i)]
        rate = amount(fixed[i]/cap[i]) if i not in assigned else 0
        sites.append(f"⟨.{mode}, {cap[i]}, {amount(fixed[i])}, {rate}, {used}⟩")
        active.append(assigned.get(i, int(used > 0)))
    decision = dict(active=active, ship=shipment)
    require(identity("facility-point", decision) == node["decision"], "/decision", "recovery mismatch")
    ys = ", ".join("true" if y else "false" for y in active)
    lo, hi = (amount(scalar("Rat", node[k], "/"+k)) for k in ("lower", "upper"))
    return unit, f"[{', '.join(sites)}] [{ys}] {amount(shipping)} {lo} {hi}"


def generate(instance, report):
    """Only called on a locally reconstructed report. No Lean code comes from the archive."""
    body, library, _ = vector._library([LIBRARY])
    names = ["Opening.lower", "Opening.exact_recovery", "Opening.transfer", "Opening.certify"]
    source = ["import ORProof.Audit", body, "namespace Projection", "open Opening"]
    nodes, cuts = [], []
    for i,node in enumerate(report["nodes"]):
        if node["certificate"]["kind"] == "cut":
            cuts.append(i)
            continue
        unit, args = projection(dict(instance.parameters), node)
        name = f"node{i}"
        names.append("Projection."+name)
        nodes.append(dict(index=i, unit=unit, decision=node["decision"]))
        source.append(f"theorem {name} : Claim {args} :=\n"
                      "  certify _ _ _ _ _ (by rfl) (by rfl) (by rfl) (by rfl)")
    source.append("end Projection")
    source.extend(f"run_cmd ORProof.audit `{name}" for name in names)
    return "\n".join(source)+"\n", names, library, nodes, cuts


def check(raw, report, *, extended=False, synthetic_budget=None, receipt=None):
    require(type(report) is dict, "/report", "missing flow evidence")
    before = verify(expect=PIN)
    require(before["status"] == "unchanged", "/source", "core drift")
    if synthetic_budget is None:
        checked = cap41(raw, report, extended=extended)
        protocol = "cap41-followup" if extended else "cap41-primary"
    else:
        require(not extended, "/budget", "cannot mix synthetic and public protocols")
        checked = study(raw, synthetic_budget, report)
        protocol = "synthetic"
    source, names, library, nodes, cuts = generate(parse(raw), checked)
    version = kernel.build(kernel.ROOT)
    status, deps, log = kernel.check_module(kernel.ROOT, source, names)
    require(status == "accepted", "/lean", status+": "+log[:1200])
    require(before["current"] == verify(expect=PIN)["current"], "/source", "source changed during run")
    result = dict(schema="orproof.opening-projection.v1", protocol=protocol,
                  flow_report=identity("facility-flow", checked), scope=checked["scope"],
                  library=library, toolchain=version, target=kernel.digest(source),
                  nodes=nodes, cuts_checked_by_python=cuts, axioms=deps,
                  opening_projection=status, global_bound="python_replay")
    if receipt is not None:
        compare(receipt, result, "/receipt")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("report", type=Path)
    parser.add_argument("--extended", action="store_true")
    parser.add_argument("--replay", type=Path)
    args = parser.parse_args()
    try:
        saved = load(args.replay) if args.replay else None
        require(not args.replay or type(saved) is dict, "/receipt", "expected saved receipt")
        result = check(args.input.read_bytes(), load(args.report), extended=args.extended, receipt=saved)
        print(json.dumps(result, sort_keys=True, separators=(",", ":")))
    except (ValueError, OSError, TimeoutExpired, RuntimeError) as exc:
        print(json.dumps(dict(status="rejected", reason=str(exc))))
        sys.exit(2)
