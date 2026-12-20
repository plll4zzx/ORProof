"""Extend two existing Lean modules with a proof on the actual branch Task."""
import json

from core.math import Diagnostic, identity
from core.synthesis.branch_policy import box, location, require
from core.synthesis.face import combine
from core.transforms.symbolic import bound, endpoints
from formal import branch_bound, face, kernel
from formal.semantics import _literal


def _path(path):
    require(type(path) is str and all(s in "LR" for s in path), "E_SCOPE", "/path", "branch path", path)
    return "["+",".join("true" if c == "L" else "false" for c in path)+"]"


def _price(cert):
    return f"⟨{cert['denominator']}, {cert['weights']}⟩"


def _log(receipt):
    cuts = []
    for step in receipt["tree"]["steps"]:
        a = step["action"]
        left, right = [_price(k["certificate"]) for k in step["children"]]
        cuts.append(f"⟨{_path(a['path'])}, {step['axis']}, ({a['cut']}), {left}, {right}⟩")
    return "["+",".join(cuts)+"]"


def _registered(receipt, path):
    if not path:
        return receipt["initial"]["certificate"]
    return next(child["certificate"] for s in receipt["tree"]["steps"]
                for child in s["children"] if child["path"] == path)


def candidate(reply, choice):
    """Untrusted projection from inspect and the proposed equality argument."""
    path = choice["edit"]["path"]
    result = reply["result"]
    actions = result["request"]["actions"]
    t = box(result["target"], actions, path)
    i, side = location(actions, path)
    weights = actions[i][side] if path else result["proposal"]["weights"]
    reason = choice["reason"]
    return dict(path=path, task=t, price=bound(t, weights), proof=reason["equality"],
                checked=reason["analysis"], origins=reason["origins"])


def generate(raw, recipe, receipt, choice, proposed):
    """Render only reconstructed host objects, never Lean text from a report."""
    src, dst, _, _, recipe = endpoints(raw, recipe)
    base, names = branch_bound.generate(raw, src, dst, recipe, receipt["proposal"], receipt["initial"],
                                        receipt["request"], receipt["tree"], rule=receipt.get("rule", "bound.v1"))
    require(kernel.digest(base) == receipt["module"], "E_EVIDENCE", "/branch/module",
            "exact checked branch", "different")
    proof, checked = proposed["proof"], proposed["checked"]
    condition, prior = face.generate(proof, checked)
    edit = choice["edit"]
    path = edit["path"]
    expected = _registered(receipt, path)
    actual = proposed["price"]
    term = "sub"+path if path else "dest"
    text = ["import ORProof.FaceLink", "import ORProof.Audit", base,
            *[s for s in condition.splitlines() if not s.startswith("import ")],
            "open ORProof.FaceLink", "set_option maxHeartbeats 32000000"]
    extra = ["ORProof.FaceLink."+n for n in
             ("gap_iff", "slack_nonneg", "from_task", "integral", "integer_exclusion", "reduce_ratio")]

    def lemma(name, claim, value="by decide +kernel"):
        text.append(f"theorem {name} : {claim} := {value}")
        extra.append(name)

    # The branch module and the ticket selected from its checked tree form the
    # reference. A second independent projection is allowed to disagree and fail.
    text.append(f"def rootPrice : Price := {_price(receipt['initial']['certificate'])}")
    text.append(f"def cutLog : List Cut := {_log(receipt)}")
    text.append(f"def leafPrice : Price := {_price(expected)}")
    text.append(f"def submitted : Task := readTask {_literal(json.dumps(proposed['task'], separators=(',', ':')))}")
    text.append(f"def submittedPrice : Price := {_price(actual)}")
    lemma("requestedPath", f"({_path(proposed['path'])} : List Bool) = {_path(path)}")
    lemma("leafIdentity", f"leafAt dest rootPrice cutLog {_path(path)} = some ({term}, leafPrice)")
    lemma("taskMatch", f"submitted = {term}")
    lemma("multipliersMatch", "submittedPrice = leafPrice")
    lemma("scalePositive", "0 < leafPrice.scale")
    lemma("rowCount", f"leafPrice.weights.length = (SymbolicMap.rows {term}).length")
    lemma("nonnegativePrices", "leafPrice.weights.all (fun k => decide (0 ≤ k)) = true")
    lemma("exactResidual", f"residual {term} leafPrice.scale leafPrice.weights = ({actual['residual']} : Int)")
    text.append(f"def selectedRows := support {term} leafPrice")
    sources = []
    for atom in proof["atoms"]:
        tag, j = atom["source"]
        require(tag in ("lo", "hi", "row"), "E_FACE", "/source", "known origin", tag)
        sources.append(f"(Source.{tag} {j}, ({atom['price']} : Int))")
    labels = ", ".join("some "+_literal(item["name"]) for item in proposed["origins"])
    lemma("selectedSources", "selectedRows = ["+", ".join(sources)+"]")
    lemma("selectedNames", f"selectedRows.map (fun a => label {term} a.1) = [{labels}]")
    lemma("formsFromTask", f"selectedRows.map (fun a => form {term} a.1) = rs")
    lemma("objectiveFromTask", f"gapForm {term} leafPrice = gap")
    premises = f"∀ d x, Relaxed {term} d x → atBound {term} leafPrice d x → "
    lemma("linkedSlacks", premises+"tight rs (d :: x)",
          f"by\n  intro d x hx hz\n  have facts := from_task {term} leafPrice rs gap formsFromTask "
          "objectiveFromTask d x hx hz\n  exact zeroSlacks d hx.positive x facts.1 facts.2")
    for f in checked["fixed"]:
        j = f["column"]
        u, v = f["value"]["rat"]
        terms = next(r["terms"] for r in proof["basis"] if r["column"] == j)
        vec = combine(proof["atoms"], terms, len(checked["gap"]))
        a, b = -vec[0], vec[j+1]
        lemma(f"columnOK{j}", f"{j} < {term}.variables.length ∧ 0 < ({v} : Int)")
        lemma(f"linked{j}", premises+f"({v} : Int) * x[{j}]?.getD 0 = ({u}) * d",
              f"by\n  intro d x hx hz\n  have facts := from_task {term} leafPrice rs gap formsFromTask "
              f"objectiveFromTask d x hx hz\n  exact reduce_ratio ({a}) ({b}) ({u}) ({v}) d _ "
              f"(by decide +kernel) (by decide +kernel) (forced{j} d hx.positive x facts.1 facts.2)")
    j, k = edit["column"], edit["cut"]
    u, v = next(f["value"]["rat"] for f in checked["fixed"] if f["column"] == j)
    lemma("splitLegal", f"legal {term} {j} ({k}) = true")
    lemma("excludeIntegerContact",
          f"∀ x, (problem {term}).feasible () x → leafPrice.scale * (norm {term}).cost x ≠ "
          f"residual {term} leafPrice.scale leafPrice.weights",
          f"integer_exclusion {term} leafPrice {j} ({u}) ({v}) ({k}) (by decide +kernel) "
          f"(by decide +kernel) (by decide +kernel) linked{j}")
    text.extend("run_cmd ORProof.audit `"+n for n in extra)
    return "\n".join(text)+"\n", names+prior+extra


def certify(raw, recipe, receipt, choice, reply):
    proposed = candidate(reply, choice)
    reason = choice["reason"]
    code, names = generate(raw, recipe, receipt, choice, proposed)
    old, _ = face.generate(proposed["proof"], proposed["checked"])
    require(kernel.digest(old) == reason["kernel"]["module"], "E_EVIDENCE", "/face/module",
            "exact conditional proof", "different")
    build = kernel.lake(kernel.ROOT, "build", "ORProof.FaceLink", "ORProof.Mps", "ORProof.Audit")
    if build.returncode:
        raise RuntimeError(build.stdout[-1200:])
    status, axioms, log = kernel.audited_module(kernel.ROOT, code, names)
    if status != "accepted":
        raise Diagnostic("E_KERNEL", "/face-link", "task-linked coordinates", log[-1800:])
    link = dict(branch=receipt["id"], binding=reason["binding"], path=proposed["path"],
                price=proposed["price"], edit=choice["edit"], coordinates=proposed["checked"]["fixed"],
                module=kernel.digest(code), toolchain=receipt["toolchain"], axioms=axioms)
    return dict(link, id=identity("face-link.v1", link))
