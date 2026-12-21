"""Generate inert literals only. Lean reads the original JSON independently from the typed projection."""
from hashlib import sha256
import json

from core import conflict as conflicts, transition as snapshots
from core.information import analyze
from core.recourse import plan
from core.math import Diagnostic, identity
from core.semantics import inspect, lower, read, reify, require, source_value
from formal import expected, kernel, recourse, transition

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


def _timing(raw, information, policy, report):
    """Prove a sharp threshold with one feasible table and one excluded prefix length."""
    horizon, first = report["horizon"], report["earliest"]
    args = "sourceNow.variables observations"
    names = ["ORProof.Semantics."+n for n in
             ("canDecide_iff", "blocked", "works_mono", "beforeObservation", "checkActions")]
    body = f"""
def signals : Information := readInformation {_literal(information.decode("ascii"))}
def observations := casesOf sourceNow signals
theorem linkedNow : linked sourceNow signals "{sha256(raw).hexdigest()}" {horizon} = true :=
  by decide +kernel
theorem stageNow : signals.decision_stage = {report['decision_stage']} := by decide +kernel
theorem zeroNow : Works {args} 0 ↔ ∃ p, (problem sourceNow).feasible () p :=
  beforeObservation _ _ (by decide +kernel) (by decide +kernel)
"""
    names.extend(["linkedNow", "stageNow", "zeroNow"])

    def table(tag, data, stage):
        names.append(tag+"Now")
        return f"""
def {tag}Table := readActions {_literal(data)}
theorem {tag}Now : ∃ π, Admissible {args} {stage} π ∧
    outputs observations {stage} π = {tag}Table :=
  checkActions _ _ _ _ (by decide +kernel) (by decide +kernel)
"""

    if policy is not None:
        body += table("submitted", policy.decode("ascii"), "signals.decision_stage")
        body += f"theorem actionsNow : submittedTable = readActions {_literal(json.dumps(report['actions']))} := by decide +kernel\n"
        names.append("actionsNow")
    if first is not None:
        body += table("earliest", json.dumps(report["witness"]), first)
        body += f"""
theorem attainableNow : Works {args} {first} := by
  obtain ⟨π, ok, _⟩ := earliestNow
  exact ⟨π, ok⟩
"""
        names.append("attainableNow")
    cutoff = horizon+1 if first is None else first
    if cutoff:
        prefix = "[" + ", ".join(_literal(u) for u in report["blocked_prefix"]) + "]"
        body += f"""
theorem excludedNow : ¬ Works {args} {cutoff-1} :=
  blocked _ _ _ {prefix} (by decide +kernel) (by decide +kernel)
"""
        names.append("excludedNow")
        lower = "intro h; exact Nat.le_of_not_gt fun lt => excludedNow (works_mono (by omega) h)"
    else:
        lower = "intro _; exact Nat.zero_le _"
    upper = "intro h; omega" if first is None else "intro h; exact works_mono h attainableNow"
    verdict = "Works" if report["feasible"] else "¬ Works"
    body += f"""
theorem thresholdNow (k : Nat) (hk : k ≤ {horizon}) : Works {args} k ↔ {cutoff} ≤ k := by
  constructor
  · {lower}
  · {upper}
theorem decisionNow : {verdict} {args} signals.decision_stage := by
  rw [thresholdNow _ (by decide +kernel)]
  decide +kernel
"""
    names.extend(["thresholdNow", "decisionNow"])
    return body, names


def _conflict(report):
    entries = []
    for row in report["members"]:
        point = row["point"]
        require(type(point) is list and all(type(x) is int for x in point),
                "/conflict", "integer deletion witness", "invalid")
        key = f'({_literal(row["scenario"])}, {_literal(row["rule"])})'
        entries.append(f"({key}, {point})")
    source = f"""
def conflictRows : List Conflict.Entry := [{",".join(entries)}]
theorem conflictNow : Conflict.Irreducible sourceNow conflictRows :=
  Conflict.check _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
"""
    return source, ["ORProof.Conflict.downward", "ORProof.Conflict.check", "conflictNow"]


def generate(raw, ir, best, previous=None, *, timing=None, staged=None, conflict=None, comparison=None):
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
    if timing is not None:
        proof, declarations = _timing(raw, *timing)
        body += proof
        names.extend(declarations)
    header = """import ORProof.Semantics
open ORProof ORProof.Semantics
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
"""
    if timing is not None:
        header = "import ORProof.Information\n"+header
    if staged is not None:
        proof, declarations = recourse.declarations(timing[0], *staged)
        body += proof
        names.extend(declarations)
        header = "import ORProof.Recourse\n"+header
    if comparison is not None:
        prior, report = comparison
        body += _declarations("Old", *prior)[0]
        names.extend(["agreesOld","meaningOld","proposalOld","sameOld","originalOld","requestedOld"])
        proof, declarations = transition.declarations(report, prior[2])
        body += proof
        names.extend(declarations)
        header = "import ORProof.Transition\n"+header
    if conflict is not None and best is None:
        proof, declarations = _conflict(conflict)
        body += proof
        names.extend(declarations)
        header = "import ORProof.Conflict\n"+header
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


def certify(raw, *, candidate=None, prior=None, replay=None, information=None, policy=None,
            commitments=None, program=None, conflict=False, compare_with=None):
    require(compare_with is None or prior is None, "/transition", "one predecessor", "mixed modes")
    require(program is None or commitments is not None, "/program", "host commitments", "missing")
    require(commitments is None or (information is not None and policy is None),
            "/commitments", "signals without a single-stage action table", "invalid")
    require(policy is None or information is not None, "/policy", "information contract", "missing")
    schedule = None if commitments is None else plan(raw, information, commitments, program)
    analysis = None if information is None else analyze(raw, information, policy)
    ir = lower(raw if candidate is None else candidate)
    summary = inspect(raw, ir)
    best = summary["best"]
    if prior is not None:
        require(best is not None and ir.contract.guarantees[0].kind=="optimal",
                "/previous","optimal witness required","no optimality claim")
    prev, transfer = (None, None) if prior is None else _transfer(raw, prior, best)
    timing = None if analysis is None else (information, policy, analysis)
    staged = None if schedule is None else (commitments, program, schedule)
    diagnosis = conflicts.diagnose(raw) if conflict else None
    if conflict:
        conflicts.verify(ir, diagnosis, best)
    comparison = snapshots.analyze(compare_with, raw) if compare_with is not None else None
    checks = expected.Expectations()
    requested = expected.fixed(checks, "Now", raw, best)
    old = prev if prev is not None else comparison[0] if comparison is not None else None
    if old is not None:
        expected.fixed(checks, "Old", old[0], old[2])
    if prev is not None:
        checks.theorem("retained", f"Transform.Bound (minimum sourceNow) ({prev[2]['value']} : Int)")
    if comparison is not None:
        expected.transition(checks, raw, comparison, best)
    if diagnosis is not None and best is None:
        expected.conflict(checks, diagnosis)
    if timing is not None:
        expected.information(checks, raw, timing)
    if staged is not None:
        expected.recourse(checks, information, staged)
    source, names, target = generate(raw, ir, best, prev, timing=timing, staged=staged,
                                     conflict=diagnosis, comparison=comparison)
    require(target == requested, "/target", "original claim", "mismatch")
    source, names = checks.attach(source, names)
    version = kernel.build(kernel.ROOT)
    library = "Semantics" if timing is None else "Information" if staged is None else "Recourse"
    extra = ["ORProof.Conflict"] if conflict and best is None else []
    if comparison is not None:
        extra.append("ORProof.Transition")
    built = kernel.lake(kernel.ROOT,"build","ORProof."+library,"ORProof.Expected",*extra)
    if built.returncode:
        raise RuntimeError(built.stdout[-1200:])
    status, axioms, log = kernel.audited_module(kernel.ROOT, source, names)
    if status!="accepted":
        raise Diagnostic("E_KERNEL","/declaration","accepted",log[-1600:])
    scope = dict(input=sha256(raw).hexdigest(), ir=ir.id, problem=ir.instance.problem.id,
                 contract=ir.contract.id, instance=ir.instance.id, unit=ir.unit,
                 scenarios=[name for name,_ in ir.links], decision=identity("fixed-point",best["point"]) if best else None)
    libs = {n:kernel.digest((kernel.ROOT/"ORProof"/(n+".lean")).read_text(encoding="utf8"))
            for n in ["Semantics","Optimization","Loop","Transform","Audit","Expected"]}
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
    if analysis is not None:
        libs["Information"] = kernel.digest((kernel.ROOT/"ORProof/Information.lean").read_text(encoding="utf8"))
        receipt["information"] = analysis
        receipt["trust"]["signals"] = "host_declared_public_histories"
    if schedule is not None:
        libs["Recourse"] = kernel.digest((kernel.ROOT/"ORProof/Recourse.lean").read_text(encoding="utf8"))
        receipt["recourse"] = schedule
        receipt["trust"]["commitments"] = "host_schedule_and_signal_origin"
    if conflict:
        if best is None:
            libs["Conflict"] = kernel.digest((kernel.ROOT/"ORProof/Conflict.lean").read_text(encoding="utf8"))
            receipt["evidence"]["conflict"] = "conflictNow"
        receipt["conflict"] = diagnosis
    if comparison is not None:
        libs["Transition"] = kernel.digest((kernel.ROOT/"ORProof/Transition.lean").read_text(encoding="utf8"))
        receipt["evidence"]["prior_status"] = "priorStatus"
        receipt["transition"] = comparison[1]
    receipt["id"] = identity("fixed-receipt",receipt)
    if replay is not None:
        require(identity("replay", replay)==identity("replay", receipt),
                "/replay","exact regenerated receipt","mismatch")
    return receipt
