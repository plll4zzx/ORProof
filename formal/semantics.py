"""Generate inert literals only. Lean reads the original JSON independently from the typed projection."""
from hashlib import sha256
import json

from core.math import Diagnostic, identity
from core.semantics import inspect, lower, read, reify, require, source_value
from formal import kernel

BASE = ["coverage", "bound", "certify", "reuseLower", "runOptimal", "correspondence"]


def _literal(text):
    # Only ASCII identifiers and JSON whitespace/syntax are supported by this profile.
    require(text.isascii(), "/", "ASCII JSON", "non-ASCII")
    return json.dumps(text, ensure_ascii=True)


def _typed(ir):
    """Extract checked terms in evaluation order, keeping both sides of ≤."""
    def expression(term):
        columns = []
        while term.op=="+":
            term, product = term.args
            coefficient, variable = product.args
            columns.append([coefficient.value,variable.value])
        return dict(offset=term.value, columns=columns[::-1])

    p = ir.instance.problem
    constraints = iter(p.constraints)
    rows = [[[expression(t) for t in next(constraints).args] for _ in rules]
            for _,rules in ir.links]
    return json.dumps(dict(rows=rows,objective=expression(p.objective)),separators=(",",":"))


def _declarations(tag, raw, ir, best):
    compiled = json.dumps(reify(ir), separators=(",",":"))
    if best is None:
        answer = "none"
        target = f"Impossible source{tag}"
        proof = f"empty compiled{tag} (by decide +kernel) (by decide +kernel)"
        claim = f"Impossible compiled{tag}"
    else:
        target, claim, proof = _positive(tag, ir, best)
        answer = f"(some ({best['point']}, ({best['value']} : Int)))"
    return f"""
def source{tag} : Task := readTask {_literal(raw.decode("utf8"))}
def compiled{tag} : Task := readTask {_literal(compiled)}
def typed{tag} : Typed := readTyped {_literal(_typed(ir))}
theorem agrees{tag} : typed{tag} = syntaxOf source{tag} := by decide +kernel
theorem meaning{tag} (ρ : Env) :
    typed{tag}.accepts ρ = safe source{tag} (assignment source{tag}.variables ρ) ∧
    typed{tag}.objective.eval ρ = cost source{tag} (assignment source{tag}.variables ρ) :=
    correspondence source{tag} typed{tag} agrees{tag} ρ
theorem proposal{tag} : {claim} := {proof}
theorem same{tag} : source{tag} = compiled{tag} := by decide +kernel
theorem original{tag} : {target} := proposal{tag}
theorem requested{tag} : Requested source{tag} {answer} := original{tag}
""", target


def _positive(tag, ir, best):
    pair = best["point"], best["value"]
    require(type(pair[0]) is list and all(type(i) is int for i in pair[0]) and type(pair[1]) is int,
            "/witness", "integer decision and cost", "malformed")
    point = f"({pair[0]} : Point)"
    if ir.contract.guarantees[0].kind=="feasible":
        return (f"Possible source{tag} {point}", f"Possible compiled{tag} {point}",
                "witness _ _" + " (by decide +kernel)"*3)
    witness = f"{point} ({pair[1]} : Int)"
    return (f"Claim source{tag} {witness}", f"Claim compiled{tag} {witness}",
            "certify _ _ _" + " (by decide +kernel)"*5)


def generate(raw, ir, best, previous=None):
    body, target = _declarations("Now", raw, ir, best)
    names = ["ORProof.Semantics."+n for n in BASE] + ["agreesNow","meaningNow","proposalNow","sameNow","originalNow","requestedNow"]
    if previous is not None:
        old_raw, old_ir, old_best = previous
        body += _declarations("Old", old_raw, old_ir, old_best)[0]
        amount = old_best["value"]
        body += f"""
theorem retained : Transform.Bound (minimum sourceNow) ({amount} : Int) := by
  apply reuseLower sourceOld sourceNow _ (by rfl) (by
    simp [sourceOld, sourceNow, List.subset_def]
    <;> grind) (by rfl) (by rfl)
  intro x hx
  have h := originalOld.2.2.2 x hx
  change better sourceOld (cost sourceOld _) (cost sourceOld x) = true at h
  rw [originalOld.2.1] at h
  simpa [minimum, better, sourceOld] using h
"""
        names.extend(["agreesOld","meaningOld","proposalOld","sameOld","originalOld","requestedOld","retained"])
    header = """import ORProof.Semantics
open ORProof ORProof.Semantics
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
"""
    audit = "".join(f"run_cmd ORProof.audit `{n}\n" for n in names)
    return header+body+audit, names, target


def _transfer(raw, prior, best):
    old, new = read(prior), read(raw)
    unchanged = all(old[k]==new[k] for k in old if k!="scenarios")
    require(unchanged and old["direction"]=="minimize" and
            all(s in new["scenarios"] for s in old["scenarios"]), "/previous",
            "only add scenarios to an unchanged minimization task", "scope changed")
    ir = lower(prior)
    old_best = inspect(prior, ir)["best"]
    require(old_best is not None, "/previous", "feasible predecessor", "infeasible")
    failed, _ = source_value(new, old_best["point"])
    return (prior, ir, old_best), dict(input=sha256(prior).hexdigest(), old=old_best,
                                      violations=failed, feasible=not failed,
                                      lower=old_best["value"], closes=old_best["value"]==best["value"])


def certify(raw, *, candidate=None, prior=None, replay=None):
    ir = lower(raw if candidate is None else candidate)
    summary = inspect(raw, ir)
    best = summary["best"]
    if prior is not None:
        require(best is not None and ir.contract.guarantees[0].kind=="optimal",
                "/previous","optimal witness required","no optimality claim")
    prev, transfer = (None, None) if prior is None else _transfer(raw, prior, best)
    source, names, target = generate(raw, ir, best, prev)
    version = kernel.build(kernel.ROOT)
    built = kernel.lake(kernel.ROOT,"build","ORProof.Semantics")
    if built.returncode:
        raise RuntimeError(built.stdout[-1200:])
    status, axioms, log = kernel.audited_module(kernel.ROOT, source, names)
    if status!="accepted":
        raise Diagnostic("E_KERNEL","/declaration","accepted",log[-1600:])
    scope = dict(input=sha256(raw).hexdigest(), ir=ir.id, problem=ir.instance.problem.id,
                 contract=ir.contract.id, instance=ir.instance.id, unit=ir.unit,
                 scenarios=[name for name,_ in ir.links], decision=identity("fixed-point",best["point"]) if best else None)
    libs = {n:kernel.digest((kernel.ROOT/"ORProof"/(n+".lean")).read_text(encoding="utf8"))
            for n in ["Semantics","Optimization","Loop","Transform","Audit"]}
    clauses = [dict(source=f"/scenarios/{i}/rows/{j}", scenario=name, rule=rule)
               for i,(name,rules) in enumerate(ir.links) for j,rule in enumerate(rules)]
    for clause, term in zip(clauses, ir.instance.problem.constraints):
        clause.update(term=term.id, path=term.path)
    receipt = dict(coverage="declared_scenarios", evidence=dict(
                       meaning="meaningNow", binding="sameNow", requested="requestedNow",
                       actual="proposalNow", checked_against="originalNow"), clauses=clauses, schema="orproof.fixed.receipt.v1", scope=scope, result=summary, transfer=transfer,
                   target=target, module=kernel.digest(source), libraries=libs,
                   toolchain=version, axioms=axioms, status=("instance_infeasible" if not best else
                           "instance_"+ir.contract.guarantees[0].kind),
                   trust=dict(source="host_bytes_and_lean_json_decoder", typed_ir="python_reification",
                              kernel="lean", runtime="open", intent="external", release="withheld"))
    receipt["id"] = identity("fixed-receipt",receipt)
    if replay is not None:
        require(identity("replay", replay)==identity("replay", receipt),
                "/replay","exact regenerated receipt","mismatch")
    return receipt
