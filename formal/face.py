"""Kernel audit of conditional equalities. No assertion of LP attainability."""
from core.math import Diagnostic, identity
from core.synthesis.face import combine, verify
from formal import kernel


def generate(proof, checked):
    atoms = proof["atoms"]
    rows = [a["form"] for a in atoms]
    weights = [a["price"] for a in atoms]
    gap = checked["gap"]
    n = len(gap)-1
    names = ["ORProof.Face."+k for k in ("equality", "active", "coordinate", "inconsistent")]
    code = ["import ORProof.Face", "import ORProof.Audit", "open ORProof.Semantics ORProof.Face",
            "set_option maxHeartbeats 16000000", "set_option maxRecDepth 16000",
            f"def rs : List Point := {rows}", f"def gap : Point := {gap}"]
    hyps = "(d : Int) (hd : 0 < d) (x : Point) (h : nonnegative rs (d :: x)) (hz : dot gap (d :: x) = 0)"
    code.append(f"theorem zeroSlacks {hyps} : tight rs (d :: x) := "
                f"active {n} {weights} gap rs (by decide +kernel) (by decide +kernel) "
                "(by decide +kernel) d x h hz")
    names.append("zeroSlacks")

    def vector(terms):
        coeffs = dict(terms)
        return [coeffs.get(i, 0) for i in range(len(rows))]

    if proof["conflict"] is not None:
        terms = proof["conflict"]
        a = combine(atoms, terms, n+1)[0]
        code.append(f"theorem noContact {hyps} : False := inconsistent {n} rs {vector(terms)} "
                    f"({a}) (by decide +kernel) (by decide +kernel) d hd x (zeroSlacks d hd x h hz)")
        names.append("noContact")
    for fixed in checked["fixed"]:
        j = fixed["column"]
        terms = next(b["terms"] for b in proof["basis"] if b["column"] == j)
        row = combine(atoms, terms, n+1)
        a, b = -row[0], row[j+1]
        name = f"forced{j}"
        code.append(f"theorem {name} {hyps} : ({b} : Int) * x[{j}]?.getD 0 = ({a}) * d := "
                    f"coordinate {n} {j} rs {vector(terms)} ({a}) ({b}) "
                    "(by decide +kernel) d x (zeroSlacks d hd x h hz)")
        names.append(name)
    code.extend("run_cmd ORProof.audit `"+n for n in names)
    return "\n".join(code)+"\n", names


def certify(model, leaf, proof):
    checked = verify(model, leaf, proof)
    code, names = generate(proof, checked)
    built = kernel.lake(kernel.ROOT, "build", "ORProof.Face", "ORProof.Audit")
    if built.returncode:
        raise RuntimeError(built.stdout[-1200:])
    status, axioms, log = kernel.audited_module(kernel.ROOT, code, names)
    if status != "accepted":
        raise Diagnostic("E_KERNEL", "/face", "conditional coordinate equalities", log[-1800:])
    return dict(module=kernel.digest(code), axioms=axioms, evidence=identity("face.proof", proof),
                assumptions="nonnegative_active_slacks_and_zero_unrounded_gap",
                domain="positive_common_denominator", feasibility="not_claimed")
