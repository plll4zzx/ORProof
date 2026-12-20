"""Reconstruct both endpoints and the cost map from independent Lean literals."""
import json

from core.math import Diagnostic, identity
from core.semantics import lower, read, reify, require
from core.transforms.fixed import check
from formal import kernel
from formal.semantics import _literal, _typed


def _module(raw, recipe, target, report):
    lines = ["""import ORProof.FixedMap
open ORProof ORProof.Semantics ORProof.FixedMap
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000"""]
    names = ["ORProof.FixedMap."+n for n in
             ["projection","recovery","monotone","lift","conclude","infeasible","preference"]]

    def lemma(name, statement, proof="by decide +kernel"):
        names.append(name)
        lines.append(f"theorem {name} : {statement} := {proof}")

    for tag, data in [("host",raw),("dest",target)]:
        ir = lower(data)
        compiled = json.dumps(reify(ir),separators=(",",":"))
        lines.append(f"def {tag} : Task := readTask {_literal(data.decode('ascii'))}")
        lines.append(f"def {tag}IR : Typed := readTyped {_literal(_typed(ir))}")
        lines.append(f"def {tag}View : Task := readTask {_literal(compiled)}")
        lemma(tag+"Valid", f"valid {tag} = true")
        lemma(tag+"Binding", f"{tag} = {tag}View")
        lemma(tag+"Syntax", f"{tag}IR = syntaxOf {tag}")
        lemma(tag+"Meaning",f"∀ ρ, {tag}IR.accepts ρ = safe {tag} (assignment {tag}.variables ρ) ∧ "
              f"{tag}IR.objective.eval ρ = cost {tag} (assignment {tag}.variables ρ)",
              f"correspondence {tag} {tag}IR {tag}Syntax")
    lines.append(f"def changeMap : Plan := readPlan {_literal(recipe.decode('ascii'))}")
    lemma("mapFields","wellFormed host changeMap = true")
    lemma("targetDefinition","dest = rebuild host changeMap")
    lemma("positiveScale","0 < changeMap.scale")
    lemma("allProjected","forwardOK host dest changeMap = true")
    lemma("forwardRule","Transform.Relaxes (norm host) (norm dest) (rel changeMap) (convert changeMap)",
          "projection _ _ _ allProjected")
    if report["kind"]=="exact":
        lemma("allRecovered","backOK host dest changeMap = true")
        lemma("backRule","Transform.Recovers (norm host) (norm dest) (rel changeMap) "
              "(convert changeMap) (image changeMap.decode)", "recovery _ _ _ allRecovered")

    demo = report["reference"]["projection"]
    if demo:
        x, y = demo["original"]["point"], demo["image"]
        lemma("exampleEncode",f"image changeMap.encode {x} = {y}")
        lemma("exampleHost",f"Possible host {x}","witness _ _ hostValid (by decide +kernel) (by decide +kernel)")
        lemma("exampleTarget",f"Possible dest {y}","witness _ _ destValid (by decide +kernel) (by decide +kernel)")
    terminal = report["terminal"]
    if terminal is None:
        lemma("targetEmpty","Impossible dest","empty _ destValid (by decide +kernel)")
        lemma("originalEmpty","Impossible host","infeasible _ _ _ hostValid forwardRule targetEmpty")
    else:
        y, v = terminal["point"], terminal["value"]
        lemma("targetOptimum",f"Claim dest {y} ({v} : Int)",
              "certify _ _ _ destValid"+" (by decide +kernel)"*4)
        transfer = report["transfer"]
        direction = read(raw)["direction"]
        dual = "lower" if direction=="minimize" else "upper"
        bound = transfer["bounds"][dual]
        lemma("normalizedBound",f"Transform.Bound (norm host) (oriented host.direction ({bound} : Int))",
              f"FixedMap.lift host dest changeMap positiveScale forwardRule {y} ({v} : Int) targetOptimum")
        lemma("originalBound",f"∀ x, (problem host).feasible () x → better host ({bound} : Int) (cost host x) = true",
              "fun x hx => (preference _ _ _).mpr (normalizedBound x hx)")
        if report["kind"]=="exact":
            point = [transfer["point"][k] for k in lower(raw).order]
            value = transfer["objective"]
            lemma("originalOptimum",f"Claim host {point} ({value} : Int)",
                  f"conclude host dest changeMap hostValid backRule {y} ({v} : Int) targetOptimum normalizedBound")
        else:
            refusal = report["refused"]
            lemma("attempt",f"image changeMap.decode {y} = {refusal['attempt']}")
            if refusal["violated"] or refusal["outside"]:
                lemma("invalidRecovery",f"(inBox host.variables {refusal['attempt']} && "
                      f"safe host {refusal['attempt']}) = false")
    lines.extend(f"run_cmd ORProof.audit `{name}" for name in names)
    return "\n".join(lines)+"\n",names


def certify(raw, recipe, *, goal="inspect", backend="finite", candidate=None, replay=None, response=None, project=None):
    """Replay uses only the untrusted backend observation, never a saved goal or conclusion."""
    if replay is not None and backend=="z3" and response is None:
        try:
            response = replay["observation"]["certificate"]["response"]
        except (KeyError,TypeError) as exc:
            raise Diagnostic("E_REPLAY","/observation","recorded solver observation","missing") from exc
        require(type(response) is dict,"/observation","solver observation","missing")
    report = check(raw,recipe,candidate=candidate,goal=goal,backend=backend,response=response,project=project)
    target = json.dumps(report["target"],separators=(",",":")).encode() if candidate is None else candidate
    code,names = _module(raw,recipe,target,report)
    version = kernel.build(kernel.ROOT)
    built = kernel.lake(kernel.ROOT,"build","ORProof.FixedMap")
    if built.returncode:
        raise RuntimeError(built.stdout[-1200:])
    status, axioms, log = kernel.audited_module(kernel.ROOT,code,names)
    if status!="accepted":
        raise Diagnostic("E_KERNEL","/map","audited map and original conclusion",log[-2000:])
    libs = {k:kernel.digest((kernel.ROOT/"ORProof"/(k+".lean")).read_text(encoding="utf8"))
            for k in ["FixedMap","Semantics","Optimization","Transform","Loop","Audit"]}
    report["proof"] = dict(module=kernel.digest(code),toolchain=version,libraries=libs,axioms=axioms,
                           host_claims=[k for k in names if k.startswith("original")],
                           trusted=["host_bytes","lean_json","python_extraction","module_construction"],
                           runtime_refinement="open",backend_authority="none")
    report["id"] = identity("fixed-transfer",report)
    if replay is not None and identity("transfer.archive",replay)!=identity("transfer.archive",report):
        raise Diagnostic("E_REPLAY","/replay","exact regenerated evidence","mismatch")
    return report
