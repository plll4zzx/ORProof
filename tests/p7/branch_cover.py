"""Instantiate the binary region cover theorem after replay of individual flow reports."""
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
from tests.p7.facility import cap41
from tests.p7.facility_pair import evaluate
from tests.p7.unweighted import PIN, ROOT

LIBRARY = ROOT/"library/p7/BranchCover.lean"


def encode(report):
    """The shape comes from actual paths, independently of the claimed frontier."""
    indexed = {tuple(map(tuple, n["path"])): i for i,n in enumerate(report["nodes"])}
    require(len(indexed) == len(report["nodes"]), "/paths", "duplicate node")
    internal = {path[:-1] for path in indexed if path}
    leaves = sorted(i for p,i in indexed.items() if p not in internal)
    live = [i for i in leaves if report["nodes"][i]["lower"] is not None]
    compare(report["leaves"], live, "/leaves")

    def value(x):
        return scalar("Rat", x, "/lower")

    unit = lcm(1, *(value(report["nodes"][i]["lower"]).denominator for i in live))

    def bound(x):
        if x is None:
            return "none"
        amount = value(x)*unit
        require(amount >= 0 and amount.denominator == 1, "/lower", "invalid scaled bound")
        return f"(some {int(amount)})"

    visited = set()

    def tree(p):
        require(p in indexed, "/paths", "missing branch")
        i = indexed[p]
        visited.add(i)
        n = report["nodes"][i]
        if p not in internal:
            # The Lean predicate prepends a decision while descending.
            path = ", ".join(f"({j}, {str(bool(b)).lower()})" for j,b in reversed(n["path"]))
            return f"(.leaf [{path}] {bound(n['lower'])})"
        j = n["split"]
        require(type(j) is int and j >= 0, "/split", "invalid warehouse")
        left = tree(p+((j,0),))
        right = tree(p+((j,1),))
        return f"(.split {j} {left} {right})"

    literal = tree(())
    require(len(visited) == len(indexed), "/paths", "unreachable nodes")
    return literal, bound(report["lower"]), dict(unit=unit, leaves=leaves, live=live,
        subject=identity("facility-flow", report), lower=report["lower"])


def generate(reports):
    body, library, _ = vector._library([LIBRARY])
    names = ["BranchCover.Tree.combine", "BranchCover.Tree.certify"]
    source = ["import ORProof.Audit", body, "namespace RegionChecks", "open BranchCover",
              "set_option maxRecDepth 4096", "set_option maxHeartbeats 2000000"]
    scopes = []
    for i,report in enumerate(reports):
        literal, bound, scope = encode(report)
        scopes.append(scope)
        source.append(f"def tree{i} : Tree := {literal}")
        source.append(f"theorem cover{i} : Tree.Claim tree{i} {bound} :=\n"
                      "  Tree.certify _ _ (by rfl) (by rfl)")
        names.append(f"RegionChecks.cover{i}")
    source.append("end RegionChecks")
    source.extend(f"run_cmd ORProof.audit `{name}" for name in names)
    return "\n".join(source)+"\n", names, library, scopes


def certify(checked):
    """Internal entry for locally checked reports. The leaf premises remain explicit."""
    require(len(checked) > 0, "/reports", "empty study")
    source, names, library, scopes = generate(checked)
    version = kernel.build(kernel.ROOT)
    status, deps, log = kernel.check_module(kernel.ROOT, source, names)
    require(status == "accepted", "/lean", status+": "+log[:1200])
    return dict(schema="orproof.branch-cover.v1", library=library, toolchain=version,
                target=kernel.digest(source), axioms=deps, scopes=scopes,
                conditional_cover=status, leaf_premises="required")


def check(folder, report, *, paired=False, extended=False, receipt=None):
    require(type(report) is dict and not (paired and extended), "/report", "wrong study")
    before = verify(expect=PIN)
    require(before["status"] == "unchanged", "/source", "core drift")
    if paired:
        result = evaluate(folder, report)["result"]
        spec = result["protocol"]
        trials = [result["trials"][rule][name]
                  for name in spec["inputs"] for rule in spec["rules"]]
    else:
        trials = [cap41((folder/"cap41.txt").read_bytes(), report, extended=extended)]
    proof = certify(trials)
    require(before["current"] == verify(expect=PIN)["current"], "/source", "source changed during run")
    result = dict(proof, leaf_checker="python_flow_replay")
    if receipt is not None:
        compare(receipt, result, "/receipt")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("report", type=Path)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--paired", action="store_true")
    group.add_argument("--extended", action="store_true")
    parser.add_argument("--replay", type=Path)
    args = parser.parse_args()
    try:
        saved = load(args.replay) if args.replay else None
        require(not args.replay or type(saved) is dict, "/receipt", "expected archived receipt")
        result = check(args.folder, load(args.report), paired=args.paired, extended=args.extended, receipt=saved)
        print(json.dumps(result, sort_keys=True, separators=(",", ":")))
    except (ValueError, OSError, TimeoutExpired, RuntimeError) as exc:
        print(json.dumps(dict(status="rejected", reason=str(exc))))
        sys.exit(2)
