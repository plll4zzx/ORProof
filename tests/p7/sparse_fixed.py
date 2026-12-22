"""Compile a certified nonnegative integer box through the fixed-task witness profile."""
import argparse
import json
from pathlib import Path

from checks.freeze import verify
from core.math import identity, load
from core.semantics import lower_witness, reify
from formal import kernel
from formal.semantics import _literal, _typed
from tests.p7 import implied_box as box
from tests.p7.sparse_rows import demand

# A fixed first coordinate allows a large signed constant to be represented
# as a coefficient times this radix plus a remainder. No coefficient clipping.
RADIX = 10**6


def affine(p, form):
    offset, *cs = box.dense(p.n, form)
    q, r = divmod(offset, RADIX)
    return [q, *cs], r


def compile_task(p, proof):
    variables = [dict(name="anchor", lo=RADIX, hi=RADIX)]
    variables.extend(dict(name=f"x{j}", lo=0, hi=u) for j, u in enumerate(proof["upper"], 1))
    rows = []
    for i, form in enumerate(p.rows, 1):
        coeffs, rem = affine(p, form)
        rows.append(dict(rule=f"r{i}", coefficients=coeffs, sense="le", rhs=-rem))
    objective, constant = affine(p, p.cost)
    task = dict(schema="orproof.fixed.v1", unit="scaled_mps", quantifier="fixed_all",
                coverage="complete", guarantee="feasible", variables=variables,
                scenarios=[dict(name="base", rows=rows)], direction="minimize",
                objective=objective, constant=constant)
    ir = lower_witness(json.dumps(task, separators=(",", ":")).encode())
    demand(reify(ir) == task, "fixed task round trip")
    return ir


def emit(p, proof):
    code, names, value = box.emit(p, proof)
    ir = compile_task(p, proof)
    view = json.dumps(reify(ir), separators=(",", ":"))
    point = [RADIX]+proof["incumbent"]
    result = ir.instance.evaluate(dict(zip(ir.order, point)))
    demand(result.feasible and result.objective == value*p.cost[0], "execution disagrees with candidate")
    code += [
        "open ORProof.SparseFixed",
        f"def fixed : ORProof.Semantics.Task := readTask {_literal(view)}",
        f"def arithmetic : ORProof.Semantics.Typed := readTyped {_literal(_typed(ir))}",
        f"def chosen : List Nat := {proof['incumbent']}",
        "theorem sameFixed : fixed = task model cert.upper := by decide +kernel",
        "theorem wellFormed : ORProof.Semantics.valid fixed = true := by decide +kernel",
        "theorem sameTerms : arithmetic = ORProof.Semantics.syntaxOf fixed := by decide +kernel",
        "theorem typedMeaning (ρ : ORProof.Semantics.Env) :",
        "    arithmetic.accepts ρ = ORProof.Semantics.safe fixed (ORProof.Semantics.assignment fixed.variables ρ) ∧",
        "    arithmetic.objective.eval ρ = ORProof.Semantics.cost fixed (ORProof.Semantics.assignment fixed.variables ρ) :=",
        "  ORProof.Semantics.correspondence fixed arithmetic sameTerms ρ",
        "theorem originalRows (v : List Nat) : ORProof.Semantics.safe fixed (pack v) = true ↔",
        "    allowed original (vec 1 v) := by",
        "  rw [sameFixed, safe checked, sameDomain]",
        "theorem originalCostAt (v : List Nat) :",
        "    original.cost.1 * numerator (vec 1 v) original.cost.2 =",
        "    denom original.cost.2 * ORProof.Semantics.cost fixed (pack v) := by",
        "  rw [sameFixed, objective]",
        "  exact (exactValue (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1 (vec 1 v)).2",
        "theorem chosenFeasible : ORProof.Semantics.Possible fixed (pack chosen) :=",
        "  candidate checked aggregate incumbent (by decide +kernel) sameFixed wellFormed",
        f"theorem chosenValue : ORProof.Semantics.cost fixed (pack chosen) = ({result.objective} : Int) := by",
        "  rw [sameFixed, objective]",
        "  exact cost",
        "theorem fixedToSource (y : List Int) : (ORProof.Semantics.problem fixed).Optimal () y ↔",
        "    ∃ v : List Nat, y = pack v ∧ v.length = original.columns.length ∧ best original (vec 1 v) :=",
        "  toSource sameProjection checked aggregate incumbent sameFixed y",
    ]
    names += ["sameFixed", "wellFormed", "sameTerms", "typedMeaning", "chosenFeasible",
              "chosenValue", "fixedToSource", "originalRows", "originalCostAt"]
    facts = dict(source=p.source, layout=identity("mps.layout", p.layout), problem=p.key,
                 proposal=identity("box.proposal", proof), task=ir.id, instance=ir.instance.id,
                 contract=ir.contract.id, typed=kernel.digest(_typed(ir)), exported=kernel.digest(view),
                 scaled_value=result.objective, scale=p.cost[0], value=[value.numerator, value.denominator],
                 scope="no_worse_than_incumbent" if proof["price"] else "all_feasible")
    return code, names, facts


def audit(p, proof):
    code, names, facts = emit(p, proof)
    library = {k: (box.ROOT/f"library/p7/{k}.lean").read_text(encoding="utf8")
               for k in (*box.LIBS, "SparseFixed")}
    source = "\n".join(["import Lean", "import ORProof.Semantics", *library.values(), *code]+[
        f"run_cmd ORProof.audit `{k}" for k in names])+"\n"
    status, axioms, log = kernel.audited_module(kernel.ROOT, source, names)
    if status != "accepted":
        raise RuntimeError(status+" "+log[:1100])
    return dict(**facts, libraries={k: kernel.digest(v) for k, v in library.items()},
                module=kernel.digest(source), axioms=axioms)


def project(raw):
    p = box.project(raw)
    demand(p.n+1 <= 64 and len(p.rows) <= 64, "outside fixed witness dimensions")
    return p


def batch(directory):
    cases, rejected = {}, {}
    for row, entry in box.inputs(directory):
        # A missing file or wrong digest invalidates the batch. Only profile
        # exclusions count as unsupported, never kernel or witness failures.
        raw = box.unpack(directory, entry)
        try:
            cases[row["name"]] = project(raw)
        except ValueError as exc:
            rejected[row["name"]] = dict(source=entry["mps_sha256"], reason=str(exc))
    return cases, rejected


def run(cases, proposals, *, rejected=None):
    frozen = verify(expect=box.PIN)
    demand(frozen["status"] == "unchanged", "source drift")
    demand(cases and type(proposals) is dict and cases.keys() == proposals.keys(), "proposal coverage")
    version = kernel.build(kernel.ROOT)
    results = {name: audit(p, proposals[name]) for name, p in cases.items()}
    demand(frozen["current"] == verify(expect=box.PIN)["current"], "source changed during run")
    report = dict(schema="orproof.dev.sparse_fixed.v1", source=frozen["current"],
                  registration=box.REGISTRATION if rejected is not None else None,
                  unsupported=rejected or {}, selected=len(cases)+len(rejected or {}),
                  toolchain=version, baseline=box.PIN, results=results,
                  trust=dict(checked="independent_decode_proved_lowering_and_typed_correspondence",
                             trusted=["host_bytes", "lean_elaborators", "typed_extraction", "module_generation"],
                             solver="proposal_only", optimum="open", runtime="open", production="open"))
    report["id"] = identity("sparse.fixed.report", report)
    return report


def export(path, p, proposal, receipt):
    view = json.dumps(reify(compile_task(p, proposal)), separators=(",", ":"))
    demand(kernel.digest(view) == receipt["exported"], "export changed after audit")
    with path.open("xb") as f:
        f.write(view.encode("ascii"))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    inputs = parser.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--mps", type=Path)
    inputs.add_argument("--batch", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--propose", type=Path)
    mode.add_argument("--replay", type=Path)
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--save", type=Path)
    output.add_argument("--expect", type=Path)
    parser.add_argument("--export", type=Path)
    args = parser.parse_args(argv)
    if args.export and not args.mps:
        parser.error("--export requires --mps")
    if args.mps:
        with args.mps.open("rb") as f:
            cases, rejected = {"model": project(f.read(65537))}, None
    else:
        cases, rejected = batch(args.batch)
    if args.propose:
        proposals = {k: box.search(p) for k, p in cases.items()}
        box.save(args.propose, proposals)
    else:
        proposals = load(args.replay)
    report = run(cases, proposals, rejected=rejected)
    if args.expect:
        box.check_replay(report, load(args.expect))
    if args.save:
        box.save(args.save, report)
    if args.export:
        export(args.export, cases["model"], proposals["model"], report["results"]["model"])
    print(json.dumps(dict(id=report["id"], source=report["source"], selected=report["selected"],
                          unsupported=list(report["unsupported"]),
                          values={k: v["value"] for k, v in report["results"].items()})))


if __name__ == "__main__":
    main()
