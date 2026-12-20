"""Lean replay for min-cost networks. All witnesses are checked locally before translation."""
import argparse
from fractions import Fraction
import json
from math import lcm
from pathlib import Path
from subprocess import TimeoutExpired
import sys

from checks.freeze import verify as freeze
from core.math import canonical, identity, load, scalar
from formal import kernel, vector
from library.flow import verify
from tests.p7.evidence import compare, require
from tests.p7.facility import cap41, network, parse
from tests.p7.unweighted import ROOT, PIN

LIBRARY = ROOT/"library/p7/Flow.lean"


def term(values):
    require(all(type(x) is int for x in values), "/lean", "expected integer literals")
    return "["+",".join(str(x) for x in values)+"]"


def emit(net, proof, scale, offset, lower, tag):
    """Emit numerical data, never saved Lean code or saved identifiers."""
    result = verify(net, proof)
    require(type(tag) is int and tag >= 0, "/tag", "natural index required")
    require(type(scale) is int and scale > 0 and isinstance(offset,Fraction),
            "/scale", "expected positive integer scale and exact offset")
    ns = f"Net{tag}"
    edges = ",".join(f"⟨{a.tail},{a.head},{a.lower},{a.upper},{a.cost}⟩" for a in net.arcs)
    src = [f"namespace {ns}", f"def edges : List Arc := [{edges}]",
           "def supply : Vec := "+term(net.supply)]
    scope = dict(network=net.id, certificate=identity("flow-certificate", proof),
                 scale=scale, offset=canonical(offset), lower=lower, kind=proof["kind"])
    if result["status"] == "infeasible":
        require(lower is None, "/cut", "a cut cannot carry a finite lower bound")
        inside = set(result["cut"])
        prices = [int(i in inside) for i in range(len(net.supply))]
        src += [f"def prices : Price := fun i => ({term(prices)} : Vec)[i]?.getD 0",
                "theorem excluded : ∀ xs, feasible edges supply xs ≠ true :=",
                "  cut edges supply prices (by decide +kernel)"]
        names = [ns+".excluded"]
    else:
        unit = lcm(scale,offset.denominator)
        factor, fixed = unit//scale, int(offset*unit)
        bound = scalar("Rat",lower,"/lower")*unit
        require(bound.denominator == 1, "/lower", "inexact original unit")
        scope.update(unit=unit, value=result["value"])
        src += ["def answer : Vec := "+term(proof["flow"]),
                f"def prices : Price := fun i => ({term(proof['potential'])} : Vec)[i]?.getD 0",
                f"theorem best : Optimal edges supply answer ({result['value']}) :=",
                "  optimal edges supply answer prices _ (by decide +kernel)"
                " (by decide +kernel) (by decide +kernel)",
                f"theorem bound : RegionLower edges supply {factor} ({fixed}) ({int(bound)}) :=",
                "  lift _ _ _ _ _ _ _ best (by decide +kernel) (by decide +kernel)"]
        names = [ns+".best", ns+".bound"]
    return "\n".join(src+[f"end {ns}"])+"\n", names, scope


def generate(cases):
    body, library, _ = vector._library([LIBRARY])
    source = ["import ORProof.Audit",body,"open Flow",
              "set_option maxHeartbeats 16000000", "set_option maxRecDepth 24000"]
    names = ["Flow.conservation","Flow.optimal","Flow.cut","Flow.lift"]
    scopes = []
    for i,case in enumerate(cases):
        text, roots, scope = emit(*case, i)
        source.append(text)
        scopes.append(scope)
        names.extend(roots)
    source.extend(f"run_cmd ORProof.audit `{name}" for name in names)
    return "\n".join(source)+"\n", names, library, scopes


def certify(cases, *, batch_size=4):
    require(cases and type(batch_size) is int and batch_size >= 1, "/cases", "expected nonempty batches")
    version = kernel.build(kernel.ROOT)
    batches = []
    for start in range(0, len(cases), batch_size):
        source,names,library,scopes = generate(cases[start:start+batch_size])
        status, axioms, log = kernel.check_module(kernel.ROOT, source, names)
        require(status == "accepted", f"/lean/{start}", status+": "+log[:1200])
        batches.append(dict(first=start, library=library, target=kernel.digest(source),
                            axioms=axioms, scopes=scopes))
    return dict(schema="orproof.network-proof.v1", toolchain=version, batches=batches,
                network_proofs="accepted", original_correspondence="host_projection")


def collect(instance, reports):
    """Reuse only identical network, representation, lower bound and certificate."""
    cases, mapping, seen = [], [], {}
    for report in reports:
        require(report["scope"]["instance"] == instance.id, "/instance", "foreign trial")
        refs = []
        for node in report["nodes"]:
            net, scale, offset = network(instance, node["path"])
            require(node["scale"] == scale and node["offset"] == canonical(offset),
                    "/projection", "network scale or fixed offset mismatch")
            key = identity("flow-obligation", [net.id, scale, canonical(offset),
                                               node["certificate"], node["lower"]])
            if key not in seen:
                seen[key] = len(cases)
                cases.append((net, node["certificate"], scale, offset, node["lower"]))
            refs.append(seen[key])
        mapping.append(dict(subject=identity("facility-flow", report), indices=refs))
    return cases,mapping


def audit(raw, primary, followup, *, saved=None):
    before = freeze(expect=PIN)
    require(before["status"] == "unchanged", "/source", "core drift")
    require(type(primary) is dict and type(followup) is dict, "/reports", "missing CAP reports")
    reports = [cap41(raw,primary),cap41(raw,followup,extended=True)]
    cases,mapping = collect(parse(raw),reports)
    result = dict(certify(cases), reports=mapping)
    require(before["current"] == freeze(expect=PIN)["current"], "/source", "source changed during run")
    if saved is not None:
        compare(saved,result,"/receipt")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder",type=Path)
    parser.add_argument("--replay",type=Path)
    args = parser.parse_args()
    try:
        saved = load(args.replay) if args.replay else None
        require(not args.replay or type(saved) is dict,"/receipt","expected proof receipt")
        result = audit((args.folder/"cap41.txt").read_bytes(),
                       load(args.folder/"cap41-primary.json"),
                       load(args.folder/"cap41-followup.json"), saved=saved)
        print(json.dumps(result,sort_keys=True,separators=(",",":")))
    except (ValueError,OSError,TimeoutExpired,RuntimeError) as exc:
        print(json.dumps(dict(status="rejected",reason=str(exc))))
        sys.exit(2)
