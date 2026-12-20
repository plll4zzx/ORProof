"""Kernel-checked transfer between a raw MPS task and a typed affine reformulation."""
import json
from core.math import Diagnostic, identity
from core.mps import fingerprint
from core.semantics import reify, require
from core.transforms.symbolic import endpoints, propose, check
from formal import kernel, mps
from formal.semantics import _literal, _typed


def generate(raw, src, dst, recipe, proposal, result, *, parts=None):
    host, names = mps.generate(raw, src)
    target = json.dumps(reify(dst), separators=(",", ":"))
    lines = ["import ORProof.SymbolicMap", host, "open ORProof.FixedMap ORProof.SymbolicMap",
             f"def plan : Plan := readPlan {_literal(recipe.decode('ascii'))}",
             f"def dest : Task := readTask {_literal(target)}",
             f"def terms : Typed := readTyped {_literal(_typed(dst))}"]
    names = names.copy()
    extra = ["ORProof.SymbolicMap."+n for n in
             ("roundtrip", "enclosure", "row_iff", "cost_eq", "forward", "weighted", "bound", "rawBound")]
    extra.append("ORProof.Transform.liftBound")

    def lemma(name, claim, proof="by decide +kernel"):
        extra.append(name.split()[0])
        lines.append(f"theorem {name} : {claim} := {proof}")

    lemma("destValid", "valid dest = true")
    lemma("planOK", "wellFormed original plan = true")
    lemma("rebuilt", "dest = rebuild original plan")
    lemma("termIdentity", "terms = syntaxOf dest")
    lemma("targetSemantics (ρ : Env)", "terms.accepts ρ = safe dest (assignment dest.variables ρ) ∧ "
          "terms.objective.eval ρ = cost dest (assignment dest.variables ρ)",
          "correspondence dest terms termIdentity ρ")
    lemma("projectOK", "projects original dest plan = true")
    lemma("forwardRule", "Transform.Relaxes (norm original) (norm dest) (rel plan) (convert plan)",
          "forward original dest plan projectOK")
    model_end, audit_end = len(lines), len(extra)
    if "point" in proposal:
        y, v = proposal["point"], proposal["value"]
        lemma("targetPoint", f"Possible dest {y} ∧ cost dest {y} = ({v} : Int)",
              "checked dest _ _ destValid (by decide +kernel) (by decide +kernel) (by decide +kernel)")
    cert = result["certificate"]
    d, z, w = cert["denominator"], cert["normalized"], cert["weights"]
    lemma("residualValue", f"residual dest {d} {w} = ({cert['residual']} : Int)")
    lemma("targetNormalized", f"Transform.Bound (norm dest) ({z} : Int)",
          f"SymbolicMap.bound dest {d} ({z}) {w} (by decide +kernel) (by decide +kernel) "
          "(by rw [residualValue]; decide +kernel)")
    lemma("originalNormalized", f"Transform.Bound (norm original) (convert plan ({z} : Int))",
          "Transform.liftBound forwardRule (monotone plan (by decide +kernel)) targetNormalized")
    for t, key in [("dest", "target"), ("original", "original")]:
        b = result[key+"_bound"]
        val = f"({b['value']} : Int)"
        lemma(key+"Bound", f"IsBound {t} {val}", f"rawBound {t} {val} {key}Normalized")
        inequality = {"lower": f"{val} ≤ cost {t} x", "upper": f"cost {t} x ≤ {val}"}[b["kind"]]
        lemma(key+"Direction", f"∀ x, (problem {t}).feasible () x → {inequality}",
              f"fun x hx => of_decide_eq_true ({key}Bound x hx)")
    if result["recovered"] is not None or not json.loads(recipe)["dropped"]:
        extra.append("ORProof.SymbolicMap.backward")
        lemma("noDropped", "plan.dropped = []")
        lemma("recoveryRule", "Transform.Recovers (norm original) (norm dest) (rel plan) "
              "(convert plan) (image plan.decode)",
              "backward original dest plan projectOK noDropped (by decide +kernel)")
    if result["recovered"] is not None:
        x, cost = result["recovered"]["point"], result["recovered"]["value"]
        lemma("decoded", f"image plan.decode {y} = {x}")
        lemma("originalPoint", f"Possible original {x} ∧ cost original {x} = ({cost} : Int)",
              f"by\n  have h := (recoveryRule {y} targetPoint.1.2).1\n  rw [decoded] at h\n"
              "  exact ⟨⟨wellFormed, h⟩, by decide +kernel⟩")
        lemma("originalGap", f"(norm original).cost {x} - convert plan ({z} : Int) = "
              f"({result['absolute_gap']} : Int)")
        if result["status"] == "optimal":
            extra.append("ORProof.SymbolicMap.attain")
            lemma("originalOptimum", f"Claim original {x} ({cost} : Int)",
                  "attain original _ _ originalPoint originalBound")
    if parts is not None:
        # In a nested namespace the local wellFormed theorem takes priority
        # over the predicate from FixedMap. Disambiguate the generated claim.
        model = [s.replace(" : wellFormed original plan", " : FixedMap.wellFormed original plan")
                 if s.startswith("theorem planOK ") else s for s in lines[:model_end]]
        parts.append(("model", (), "\n".join(model), names+extra[:audit_end]))
        parts.append(("root", ("model",), "\n".join(lines[model_end:]), extra[audit_end:]))
    lines.extend("run_cmd ORProof.audit `"+name for name in extra)
    return "\n".join(lines)+"\n", names+extra


def certify(raw, recipe=None, *, candidate=None, proposal=None, replay=None, goal="bound"):
    require(goal in ("bound", "recover", "optimal"), "/goal", "bound, recover or optimal", goal)
    src, dst, p, trace, recipe = endpoints(raw, recipe, candidate)
    if goal != "bound" and p["dropped"]:
        raise Diagnostic("E_TRANSFER", "/goal", "no dropped rows for recovery", p["dropped"])
    if replay is not None:
        require(type(replay) is dict and type(replay.get("proposal")) is dict and proposal is None,
                "/replay", "single recorded proposal", "missing or competing input")
        proposal = replay["proposal"]
    if proposal is None:
        proposal = propose(dst)
    result = check(src, dst, p, proposal)
    if goal != "bound" and result["recovered"] is None:
        raise Diagnostic("E_TRANSFER", "/goal", "target witness for recovery", "absent")
    if goal == "optimal" and result["status"] != "optimal":
        raise Diagnostic("E_GAP", "/goal", "closed bound", result["absolute_gap"])
    code, names = generate(raw, src, dst, recipe, proposal, result)
    version = kernel.build(kernel.ROOT)
    build = kernel.lake(kernel.ROOT, "build", "ORProof.Mps", "ORProof.SymbolicMap")
    if build.returncode:
        raise RuntimeError(build.stdout[-1200:])
    status, axioms, log = kernel.audited_module(kernel.ROOT, code, names)
    if status != "accepted":
        raise Diagnostic("E_KERNEL", "/map", "accepted map and bound", log[-2400:])
    libs = {n: kernel.digest((kernel.ROOT/"ORProof"/(n+".lean")).read_text(encoding="utf8"))
            for n in ("Mps", "SymbolicMap", "FixedMap", "Semantics", "Optimization", "Loop", "Transform", "Audit")}
    receipt = dict(schema="orproof.symbolic-map.v1", source=fingerprint(raw), recipe=fingerprint(recipe),
                   original=src.id, target=dst.id, goal=goal, clauses=trace,
                   proposal=proposal, result=result, toolchain=version, module=kernel.digest(code),
                   libraries=libs, axioms=axioms, trust=dict(input="host_bytes_and_lean_decoders",
                   extraction="python_reification", solver="none", runtime="open", release="withheld"))
    receipt["id"] = identity("symbolic-map", receipt)
    if replay is not None:
        require(identity("archive", replay) == identity("archive", receipt), "/replay",
                "regenerated receipt", "mismatch")
    return receipt
