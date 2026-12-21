"""Check minimum procurement under one explicitly selected, pending synthetic offer."""
import argparse
import json
from pathlib import Path
import subprocess

from core.math import Diagnostic, identity
from core.wire import MODULE, REPORT
from formal import repair
from library.allocation.data import snapshot
from library.allocation.model import flow_model, original
from library.flow_priority import assess

PLAN = "orproof.procurement-plan.v1"
SCHEMA = "orproof.procurement-result.v1"


def require(condition, code, path):
    if not condition:
        raise Diagnostic(code, path, "matching synthetic procurement study", "invalid")


def prepare(spec, proposal):
    child = snapshot(spec, proposal)
    require(child.proposal and spec["provenance"]["kind"] == "synthetic"
            and all(r.approval == "synthetic" for r in child.rules), "E_AUTHORITY", "/proposal")
    parent = snapshot(spec, child.parent)
    original_flow = flow_model(parent, original(parent))
    offered = flow_model(child, original(child))
    # Only previously empty purchase buckets can be priced as new units.
    quotes = []
    for j, cap in enumerate(child.capacity):
        if child.purchase_limits[j]:
            require(parent.capacity[j] == 0 and cap <= child.purchase_limits[j], "E_AUTHORITY", "/capacity")
            quotes.append(dict(index=j, bucket=child.buckets[j], limit=cap, unit_price=child.price[j]))
        else:
            require(parent.capacity[j] == cap and parent.price[j] == child.price[j], "E_SCOPE", "/regular")
    plan = dict(schema=PLAN, parent=parent.id, proposal=child.id, original=original_flow.form.id,
                derived=offered.form.id, quotes=quotes, units=spec["units"],
                priority=["procurement", "total_cost", "changes"], purpose="synthetic_analysis")
    return dict(plan, id=identity(PLAN, plan)), original_flow, offered


def certificate(model, fees, evidence):
    network = model.network
    report = assess(network, fees, evidence=evidence)
    report["proof"] = repair.check(network, fees, report)
    if report["result"]["status"] == "infeasible":
        cut = set(report["result"]["cut"])
        s = model.snapshot
        report["cut_labels"] = dict(orders=[k for i,k in enumerate(s.orders) if i in cut],
                                    buckets=[k for j,k in enumerate(s.buckets) if len(s.orders)+j in cut],
                                    sink=len(network.supply)-1 in cut, irreducible="open")
    return report


def evaluate(spec, proposal, expected, *, saved=None):
    plan, base, offered = prepare(spec, proposal)
    require(plan["id"] == expected, "E_BINDING", "/plan")
    def proof(name):
        if saved is None:
            return None
        require(type(saved.get(name)) is dict and type(saved[name].get("evidence")) is dict,
                "E_EVIDENCE", "/"+name)
        return saved[name]["evidence"]

    before = certificate(base, [0]*len(base.network.arcs), proof("before"))
    require(before["result"]["status"] == "infeasible", "E_SCOPE", "/parent")
    fees = [0]*len(offered.network.arcs)
    for row in plan["quotes"]:
        j = row["index"]
        arc = offered.network.arcs[j]
        require((arc.tail, arc.head, arc.lower, arc.upper) ==
                (len(offered.snapshot.orders)+j, len(offered.network.supply)-1, 0, row["limit"]),
                "E_MAPPING", "/quotes")
        fees[j] = row["unit_price"]
    after = certificate(offered, fees, proof("after"))
    candidate = None
    if after["result"]["status"] == "optimal":
        xs = after["evidence"]["flow"]
        decoded = offered.decode(xs)
        point = decoded["point"]
        require(decoded["feasible"] and decoded["score"] == decoded["encoded_score"],
                "E_RECOVERY", "/point")
        purchase = {q["bucket"]: xs[q["index"]] for q in plan["quotes"]}
        amount = sum(purchase[q["bucket"]]*q["unit_price"] for q in plan["quotes"])
        require(amount == after["result"]["priority"], "E_COST", "/purchase")
        # Rebind with exactly the requested amounts. Never overwrite a source scenario.
        request = dict(spec["scenarios"][proposal], capacity=[purchase.get(k, c) for k, c in
                       zip(offered.snapshot.buckets, offered.snapshot.capacity)])
        name = "proposal-"+identity(PLAN, [plan["id"], request])
        require(name not in spec["scenarios"], "E_DUPLICATE", "/proposal")
        derived = dict(spec, scenarios={**spec["scenarios"], name: request})
        final = snapshot(derived, name)
        chosen = original(final).evaluate(point)
        old = base.form.root.evaluate(point)
        require(final.proposal and chosen["feasible"] and chosen["score"] == decoded["score"]
                and not old["feasible"] and old["failed_rules"] == [spec["roles"]["capacity"]],
                "E_RECOVERY", "/proposal")
        candidate = dict(name=name, snapshot=final.id, scenario=request, purchase=purchase,
                         score=[amount, *chosen["score"]], point=point, original_failed=old["failed_rules"])
    result = dict(schema=SCHEMA, plan=plan, before=before, after=after, candidate=candidate,
                  status="proposal" if candidate else "insufficient_offer", authorization="pending",
                  original_status="infeasible", release="withheld", acceptance="open")
    return dict(result, id=identity(SCHEMA, result))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task", type=Path)
    parser.add_argument("--proposal", required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--inspect", action="store_true")
    mode.add_argument("--output", type=Path)
    mode.add_argument("--replay", type=Path)
    parser.add_argument("--plan")
    parser.add_argument("--expect")
    args = parser.parse_args(argv)
    try:
        require((args.expect is not None) == (args.replay is not None)
                and (args.plan is not None) != args.inspect, "E_SCOPE", "/mode")
        spec = MODULE.load(args.task, "/task")
        if args.inspect:
            print(json.dumps(prepare(spec, args.proposal)[0]))
            return 0
        saved = REPORT.load(args.replay, "/receipt") if args.replay else None
        require(not args.replay or type(saved) is dict, "E_EVIDENCE", "/receipt")
        report = evaluate(spec, args.proposal, args.plan, saved=saved)
        if args.replay:
            require(report["id"] == args.expect and identity(SCHEMA, saved) == identity(SCHEMA, report),
                    "E_EVIDENCE", "/receipt")
        else:
            payload = REPORT.encode(report, "/receipt", newline=True)
            with args.output.open("xb") as out:
                out.write(payload)
        print(json.dumps(dict(id=report["id"], status=report["status"], release=report["release"],
                              score=(report["candidate"] or {}).get("score"),
                              shortage=report["after"]["result"].get("shortage"))))
        return 0
    except (ValueError, TypeError, KeyError, RecursionError, OSError, RuntimeError, subprocess.SubprocessError) as exc:
        print(json.dumps(dict(status="rejected", code=exc.code if isinstance(exc, Diagnostic) else "E_INPUT")))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
