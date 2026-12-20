"""Prove a leaf improvement, tree joins and the resulting original-cost claim."""
from time import perf_counter_ns

from core.math import Diagnostic, identity
from core.synthesis.branch_policy import require
from core.synthesis.strict_bound import derive
from formal import face_link, kernel


def generate(raw, recipe, receipt, choice, reply, link, result):
    proposed = face_link.candidate(reply, choice)
    code, names = face_link.generate(raw, recipe, receipt, choice, proposed)
    require(kernel.digest(code) == link["module"], "E_EVIDENCE", "/link", "exact leaf proof", "changed")
    lines = ["import ORProof.StrictBound", code, "open ORProof.StrictBound"]
    extra = ["ORProof.StrictBound."+n for n in ("rounded", "improves_iff", "strict_cost", "strengthen")]

    def lemma(name, claim, proof="by decide +kernel"):
        extra.append(name)
        lines.append(f"theorem {name} : {claim} := {proof}")

    tree = receipt["tree"]
    tasks, facts, cuts = {"": "dest"}, {"": "targetNormalized"}, {}
    for i, step in enumerate(tree["steps"]):
        cuts[step["action"]["path"]] = i
        for child in step["children"]:
            key = child["path"]
            tasks[key], facts[key] = "sub"+key, "sub"+key+"Bound"
        for j, update in enumerate(step["updates"]):
            facts[update["path"]] = f"merged{i}_{j}"

    path = choice["edit"]["path"]
    t = tasks[path]
    old, new = result["previous"], result["strict"]
    r = f"(residual {t} leafPrice.scale leafPrice.weights)"
    lemma("oldCeilingLow", f"leafPrice.scale * (({old} : Int) - 1) < {r}",
          "by rw [exactResidual]; decide +kernel")
    lemma("oldCeilingHigh", f"{r} ≤ leafPrice.scale * ({old} : Int)",
          "by rw [exactResidual]; decide +kernel")
    lemma("strictFormula", f"nextBound leafPrice.scale {r} ({old}) = ({new} : Int)",
          "by rw [exactResidual]; decide +kernel")
    lemma("strictGainIff", f"({new} : Int) = ({old} : Int) + 1 ↔ leafPrice.scale ∣ {r}",
          "by rw [← strictFormula]; exact improves_iff _ _ _ scalePositive oldCeilingLow oldCeilingHigh")
    lemma("strictLeaf", f"Transform.Bound (norm {t}) ({new} : Int)",
          f"by rw [← strictFormula]; exact strengthen {t} leafPrice ({old}) scalePositive "
          f"oldCeilingLow oldCeilingHigh {facts[path]} excludeIntegerContact")
    facts[path] = "strictLeaf"
    for j, update in enumerate(result["joins"]):
        key = update["path"]
        cut = cuts[key]
        step = tree["steps"][cut]
        args = " ".join(f"({update[k]})" for k in ("previous", "left", "right", "normalized"))
        name = f"strictJoin{j}"
        lemma(name, f"Transform.Bound (norm {tasks[key]}) ({update['normalized']} : Int)",
              f"BranchBound.join {tasks[key]} {step['axis']} ({step['action']['cut']}) {args} legal{cut} "
              f"{facts[key]} {facts[key+'L']} {facts[key+'R']} (by decide +kernel)")
        facts[key] = name
    z = result["normalized"]
    lemma("strictRoot", f"Transform.Bound (norm dest) ({z} : Int)", facts[""])
    lemma("strictOriginal", f"Transform.Bound (norm original) (convert plan ({z}))",
          "Transform.liftBound forwardRule (monotone plan (by decide +kernel)) strictRoot")
    for model, key, fact in (("dest", "target", "strictRoot"), ("original", "original", "strictOriginal")):
        amount = result[key]
        val = f"({amount['value']} : Int)"
        direction = f"{val} ≤ cost {model} x" if amount["kind"] == "lower" else f"cost {model} x ≤ {val}"
        lemma(key+"StrictBound", f"IsBound {model} {val}", f"rawBound {model} {val} {fact}")
        lemma(key+"StrictInequality", f"∀ x, (problem {model}).feasible () x → {direction}",
              f"fun x hx => of_decide_eq_true ({key}StrictBound x hx)")
    lemma("strictGain", f"convert plan ({z}) - convert plan ({tree['normalized']}) = ({result['gain']} : Int)")
    goal, need = receipt["request"]["goal"]["value"], tree["normalized_need"]
    if result["met"]:
        lemma("strictGoal", f"IsBound original ({goal})",
              f"BranchBound.meet plan original ({goal}) ({need}) ({z}) thresholdLink "
              "(by decide +kernel) strictOriginal")
    else:
        lemma("strictRemaining", f"({z} : Int) < ({need} : Int)")
    if result["gap"] is not None:
        point = receipt["initial"]["recovered"]
        lemma("strictGap", f"(norm original).cost {point['point']} - convert plan ({z}) = ({result['gap']} : Int)")
        if result["optimal"]:
            lemma("strictOptimum", f"Claim original {point['point']} ({point['value']} : Int)",
                  "attain original _ _ originalPoint originalStrictBound")
    lines.extend("run_cmd ORProof.audit `"+n for n in extra)
    return "\n".join(lines)+"\n", names+extra


def certify(raw, recipe, receipt, choice, reply, link):
    start = perf_counter_ns()
    result = derive(raw, recipe, receipt, link)
    code, names = generate(raw, recipe, receipt, choice, reply, link, result)
    build = kernel.lake(kernel.ROOT, "build", "ORProof.StrictBound", "ORProof.Mps", "ORProof.Audit")
    if build.returncode:
        raise RuntimeError(build.stdout[-1200:])
    ready = perf_counter_ns()
    status, axioms, log = kernel.audited_module(kernel.ROOT, code, names)
    if status != "accepted":
        raise Diagnostic("E_KERNEL", "/strict", "leaf, tree and transfer", log[-2000:])
    done = perf_counter_ns()
    proof = dict(branch=receipt["id"], link=link["id"], price=link["price"], result=result,
                 toolchain=receipt["toolchain"], module=kernel.digest(code), axioms=axioms)
    return dict(proof, id=identity("strict-bound.v1", proof)), dict(total_ns=done-start, lean_ns=done-ready)
