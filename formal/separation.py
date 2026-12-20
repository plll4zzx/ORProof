"""Replay a scenario-generation trace against the proved Lean oracle and host."""
import json

from core.math import Diagnostic, identity
from core.semantics import lower, read, reify, require
from core.synthesis.separation import search
from formal import kernel
from formal.semantics import _literal, _typed


def _answer(best):
    if best is None:
        return "none"
    return f"(some ({best['point']}, ({best['value']} : Int)))"


def _module(raw, report):
    """Private emitter: only use states reconstructed by the host, never saved text."""
    ir = lower(raw)
    data = read(raw)
    require(reify(ir)==data, "/projection", "exact clause coverage", "mismatch")
    indices = {s["name"]:i for i,s in enumerate(data["scenarios"])}

    def scenario(name):
        return f"(host.scenarios[{indices[name]}]'(by decide +kernel))"

    names = ["ORProof.Separation."+n for n in (
        "finite_total", "exact_spec", "obligations", "decrease", "retained", "conflict", "finish")]
    lines = ["""import ORProof.Separation
open ORProof ORProof.Semantics ORProof.Separation
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000""",
             f"def host : Task := readTask {_literal(raw.decode('ascii'))}",
             f"def typed : Typed := readTyped {_literal(_typed(ir))}",
             f"def compiled : Task := readTask {_literal(json.dumps(reify(ir),separators=(',',':')))}"]

    def theorem(name, target, proof):
        names.append(name)
        lines.append(f"theorem {name} : {target} := {proof}")

    decide = "(by decide +kernel)"
    theorem("wellFormed", "valid host = true", decide)
    theorem("binding", "host = compiled", decide)
    theorem("agrees", "typed = syntaxOf host", decide)
    theorem("meaning", "∀ ρ, typed.accepts ρ = safe host (assignment host.variables ρ) ∧ "
            "typed.objective.eval ρ = cost host (assignment host.variables ρ)",
            "correspondence host typed agrees")

    initial = ", ".join(map(scenario,report["seed"]))
    lines.append(f"def active0 : Active := [{initial}]")
    theorem("init0", "Admissible host active0", "start _ _"+" "+ " ".join([decide]*3))
    theorem("allChoices", "Loop.Within (machine host (fun a => exactSolve (restrict host a))) "
            "(Requested host) (missing active0 host.scenarios + 1) active0",
            "finite_total _ wellFormed _ init0")
    for i, state in enumerate(report["steps"]):
        a = f"active{i}"
        model = f"(restrict host {a})"
        best = state["best"]
        answer = _answer(best)
        theorem(f"solve{i}", f"exactSolve {model} = {answer}", decide)
        theorem(f"result{i}", f"Requested {model} {answer}",
                f"by rw [← solve{i}]; exact exact_spec _ (valid_restrict _ _ wellFormed init{i})")
        if "bound" in state:
            value = best["value"]
            theorem(f"bound{i}", f"∀ y, (problem host).feasible () y → better host ({value} : Int) "
                    "(cost host y) = true",
                    f"retained host {a} init{i}.2.2 {best['point']} ({value} : Int) result{i}")
        for j, action in enumerate(state["allowed"]):
            cut = scenario(action["scenario"])
            theorem(f"cut{i}_{j}", f"Cut host {a} {answer} {cut}", "by unfold Cut; decide +kernel")
            if action==state["applied"]:
                lines.append(f"def active{i+1} : Active := {cut} :: {a}")
                theorem(f"init{i+1}", f"Admissible host active{i+1}",
                        f"extend _ _ _ _ init{i} cut{i}_{j}")

    if report["status"]=="conflict":
        cap = report["host"]["cap"]
        theorem("limitConflict", f"¬ ∃ x, (problem host).feasible () x ∧ cost host x ≤ ({cap} : Int)",
                f"conflict host _ _ rfl bound{i} {decide}")
    elif report["status"]!="open":
        theorem("conclusion", f"Requested host {answer}",
                f"finish _ _ _ wellFormed init{i}.2.2 result{i} {decide}")
        if report["host"]["cap"] is not None and best is not None:
            cap = report["host"]["cap"]
            theorem("limitMet", f"cost host {best['point']} ≤ ({cap} : Int)", decide)
    lines.extend(f"run_cmd ORProof.audit `{n}" for n in names)
    return "\n".join(lines)+"\n", names


def prove(raw, *, replay=None, **options):
    report = search(raw, **options)
    module, names = _module(raw,report)
    version = kernel.build(kernel.ROOT)
    built = kernel.lake(kernel.ROOT,"build","ORProof.Separation")
    if built.returncode:
        raise RuntimeError(built.stdout[-1400:])
    status, axioms, log = kernel.audited_module(kernel.ROOT,module,names)
    if status!="accepted":
        raise Diagnostic("E_KERNEL","/trace","checked Lean derivation",log[-1700:])
    libs = {k:kernel.digest((kernel.ROOT/"ORProof"/(k+".lean")).read_text(encoding="utf8"))
            for k in ["Separation","Semantics","Optimization","Transform","Loop","Audit"]}
    report["proof"] = dict(module=kernel.digest(module), toolchain=version, axioms=axioms,
                           libraries=libs, checked_solves=len(report["steps"]),
                           conclusion=next((n for n in ("conclusion","limitConflict") if n in names),None),
                           trusted=["host_bytes","lean_json","python_extraction","module_construction"],
                           runtime_refinement="open", performance="python_counts_only")
    report["id"] = identity("separation.report",report)
    if replay is not None:
        require(identity("separation.archive",report)==identity("separation.archive",replay),
                "/replay","exact host reconstruction","mismatch")
    return report
