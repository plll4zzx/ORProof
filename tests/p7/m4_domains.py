"""Replay public M4 edits and submit their original points to the frozen Lean gate."""
import argparse
import json
from pathlib import Path

from core.math import identity, load
from formal import kernel
from formal.semantics import _literal
from tests.p7 import m4_transfer as transfer
from tests.p7.research_matrix import check, save
from tests.p7.unweighted import ROOT

SCHEMA = "orproof.m4.domains.v1"
LIB = ROOT/"library/p7/DomainTransfer.lean"
ITEMS = ROOT/"examples/items.json"
NAMES = ["Transfer."+name for name in """
roles exactImage localBound masterBound liftMaster
Facility.globalCost Facility.fixedOpening Facility.facility Facility.localNotGlobal
allocate priceBound Routing.complete Routing.pricing Routing.noMissedColumn
Routing.neighborhood Routing.bound Routing.routing Cover.rounded Cover.cover Cover.factor
Cover.noDouble Shop.representations Shop.shop DP.solved DP.knapsack DP.responseIff
DP.sufficient DP.balance DP.stock DP.continuationOptimal DP.realized
""".split()]


def render(tasks, answers):
    pack = load(ITEMS)
    check(type(pack["capacity"]) is int and pack["capacity"] >= 0 and
          len(pack["w"]) == len(pack["v"]) == pack["n"] and
          all(type(i) is int for i in pack["w"]+pack["v"]), "invalid item data")
    lines = [f'def capacity : Nat := {pack["capacity"]}',
             f'def items : List (Nat × Int) := {list(zip(pack["w"], pack["v"]))}']
    for case in transfer.CASES:
        data, answer = tasks[case], answers[case]
        point, amount = answer["point"], answer["upper"]
        check(type(data["ratio"]) is int and data["ratio"] == 1 and
              type(point) is list and all(type(x) is int for x in point) and type(amount) is int,
              "expected integer point and unit ratio")
        literal = _literal(json.dumps(data["model"], sort_keys=True))
        lines.extend([f'def b{case[1:]} := readTask {literal}',
                      f'def answer{case[1:]} : Point × Int := ({point}, {amount})'])
    src = LIB.read_text(encoding="utf8")
    check(src.count("-- INPUTS") == 1, "missing input marker")
    return src.replace("-- INPUTS", "\n".join(lines)) + "".join(
        f"\nrun_cmd ORProof.audit `{name}" for name in NAMES) + "\n"


def build():
    version = kernel.build(kernel.ROOT)
    kernel.lake(kernel.ROOT, "build", "ORProof.Reformulation", "ORProof.Benders",
                "ORProof.Bellman").check_returncode()
    return version


def collect(plan, directory):
    check(plan == transfer.manifest(), "source drift")
    directory.mkdir(parents=True, exist_ok=False)
    version = build()
    paths = [transfer.PUBLIC/(case+".json") for case in transfer.CASES]
    blobs, keys, _ = transfer.batch(identity("m4.plan", plan), paths, True)
    report = transfer.experiment(plan, blobs, keys, True, directory/"comparison")
    save(directory/"comparison"/"report.json", report)
    evidence = report["evidence"]
    tasks, answers = {}, {}
    for case, row in zip(transfer.CASES, evidence["rows"], strict=True):
        check(row["status"] == "proved" and all(a["status"] in ("open", "proved") for a in row["arms"]),
              "incomplete comparison for "+case)
        tasks[case] = dict(model=row["spec"]["model"], ratio=row["spec"]["ratio"])
        state = next(a["state"] for a in row["arms"] if a["mode"] == "structure")
        best = state["result"]["best"]
        answers[case] = next(r["comparison"] for r in state["trace"]["routes"] if r["name"] == best["name"])
    source = render(tasks, answers)
    (directory/"Transfer.lean").write_text(source, encoding="utf8")
    status, axioms, log = kernel.audited_module(kernel.ROOT, source, NAMES)
    (directory/"lean.log").write_text(log, encoding="utf8")
    check(status == "accepted", "domain audit failed: "+status)
    check(plan == transfer.manifest(), "changed during run")
    return dict(schema=SCHEMA, plan=plan, version=version, answers=answers,
                comparison=identity("m4.evidence", evidence),
                source=kernel.digest(source), axioms=axioms, scope="public_instances",
                runtime_refinement="open", acceptance="open")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--replay", type=Path)
    parser.add_argument("--expect")
    args = parser.parse_args()
    plan = transfer.manifest()
    check(identity("m4.plan", plan) == args.plan, "wrong experiment plan")
    check(bool(args.replay) == bool(args.expect), "paired replay inputs required")
    if args.replay:
        previous = load(args.replay)
        check(identity(SCHEMA, previous) == args.expect and previous["plan"] == plan, "wrong receipt")
    report = collect(plan, args.output)
    save(args.output/"report.json", report)
    print(json.dumps(dict(receipt=identity(SCHEMA, report), audited=len(report["axioms"]),
                          costs={k:v["upper"] for k,v in report["answers"].items()})))
    check(not args.replay or previous == report, "different evidence on replay")


if __name__ == "__main__":
    main()
