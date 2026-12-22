"""Validate a real polynomial certificate independently of the proposal search."""
from fractions import Fraction

from core.analysis.scopes import inspect_scope
from core.math import fields, scalar
from core.revision import require
from formal import kernel

BRIDGE = kernel.ROOT / "bridge"


def number(raw):
    return scalar("Rat", raw, "/certificate")


def endpoint(raw):
    return None if raw is None else number(raw)


def literal(x):
    return f"({x.numerator} : ℝ)" if x.denominator == 1 else f"(({x.numerator} : ℝ) / {x.denominator})"


def bounds(lo, hi):
    return ("True" if lo is None else f"{literal(lo)} ≤ x",
            "True" if hi is None else f"x ≤ {literal(hi)}")


def domain(lo, hi):
    if lo is None and hi is None:
        return "Set.univ", "convex_univ", "trivial trivial"
    if lo is None:
        return f"Set.Iic {literal(hi)}", "convex_Iic _", "trivial hx"
    if hi is None:
        return f"Set.Ici {literal(lo)}", "convex_Ici _", "hx trivial"
    return f"Set.Icc {literal(lo)} {literal(hi)}", "convex_Icc _ _", "hx.1 hx.2"


def check(scope, candidate, proposal):
    """Recompute a degree-d identity at d+1 distinct arguments using power sums."""
    review = inspect_scope(scope, candidate)
    model, data = review["model"], review["result"]
    require(model["kind"] == "polynomial" and model["claim"] == "global" and data["degree"] <= 8,
            "E_CAPABILITY", "/model", "global polynomial, degree at most eight", "unsupported")
    require(model["convexity"] != "required" or data["degree"] <= 2, "E_CAPABILITY",
            "/model/convexity", "quadratic or affine", data["degree"])
    fields(proposal, "/certificate", ("point", "value", "pieces"))
    lo, hi = map(endpoint, data["interval"])
    cs = list(map(number, data["coefficients"]))
    d = len(cs) - 1
    point, value = number(proposal["point"]), number(proposal["value"])
    minimize = data["direction"] == "minimize"

    def at(x):
        return sum(c * x**i for i, c in enumerate(cs))

    require((lo is None or lo <= point) and (hi is None or point <= hi) and at(point) == value,
            "E_EVIDENCE", "/certificate/point", "feasible attaining point", "mismatch")
    pieces = proposal["pieces"]
    if pieces is not None:
        singleton = lo is not None and lo == hi
        require(type(pieces) is list and len(pieces) <= 32 and (not pieces) == singleton,
                "E_COVERAGE", "/pieces", "nonempty partition or singleton", "invalid")
        prev = lo
        for i, row in enumerate(pieces):
            fields(row, "/pieces", ("interval", "weights"))
            interval, weights = row["interval"], row["weights"]
            require(type(interval) is list and len(interval) == 2 and type(weights) is list and len(weights) == d+1,
                    "E_EVIDENCE", "/pieces", "two endpoints and degree + 1 weights", i)
            a, b = map(endpoint, interval)
            require(a == prev and (a is not None or i == 0) and (b is not None or i+1 == len(pieces))
                    and (a is not None or b is not None) and (a is None or b is None or a < b),
                    "E_COVERAGE", "/pieces", "ordered adjacent intervals", i)
            prev = b
            ws = list(map(number, weights))
            require(min(ws) >= 0, "E_EVIDENCE", "/weights", "nonnegative", i)
            for x in range(d+1):
                if a is None or b is None:
                    t = b - x if a is None else x - a
                    rhs = sum(w * t**j for j, w in enumerate(ws))
                else:
                    rhs = sum(w * (x-a)**j * (b-x)**(d-j) for j, w in enumerate(ws))
                require(rhs == (at(x)-value if minimize else value-at(x)),
                        "E_EVIDENCE", "/identity", "exact polynomial identity", [i, x])
        require(prev == hi, "E_COVERAGE", "/pieces", "right endpoint", "missing")
    return review, cs, lo, hi, point, value, minimize


def piece_proof(i, row):
    a, b = map(endpoint, row["interval"])
    left, right = bounds(a, b)
    terms, proofs = [], []
    d = len(row["weights"]) - 1
    for j, w in enumerate(map(number, row["weights"])):
        if w == 0:
            continue
        term = literal(w)
        proof = f"(show 0 ≤ {term} by norm_num)"
        if a is not None and j:
            term += f" * (x - {literal(a)})^{j}"
            proof = f"(mul_nonneg {proof} (pow_nonneg (sub_nonneg.mpr ha) {j}))"
        k = j if a is None else d-j
        if b is not None and k:
            term += f" * ({literal(b)} - x)^{k}"
            proof = f"(mul_nonneg {proof} (pow_nonneg (sub_nonneg.mpr hb) {k}))"
        terms.append(term)
        proofs.append(proof)
    nonneg = proofs[0] if proofs else "le_refl 0"
    for pr in proofs[1:]:
        nonneg = f"(add_nonneg {nonneg} {pr})"
    return f"""
theorem piece{i} : ∀ x : ℝ, {left} → {right} → 0 ≤ gap x := by
  intro x ha hb
  have eq : gap x = {" + ".join(terms) or "0"} := by unfold gap objective; ring
  rw [eq] <;> exact {nonneg}
"""


def generate(scope, candidate, proposal):
    review, cs, lo, hi, point, value, minimize = check(scope, candidate, proposal)
    domain_expr, convex, args = domain(lo, hi)
    terms = [(i, literal(c)) for i, c in enumerate(cs) if i and c]
    f = literal(cs[0]) + "".join(f" + {c} * x^{i}" for i, c in terms)
    v, p = literal(value), literal(point)
    diff = f"objective x - {v}" if minimize else f"{v} - objective x"
    order = "IsLeast" if minimize else "IsGreatest"
    rule = "least" if minimize else "greatest"
    pieces = proposal["pieces"]
    names = ["coefficientsAgree", "attained"]
    raw = ", ".join(literal(number(c)) for c in scope["model"]["coefficients"])
    code = (BRIDGE / "RealBounds.lean").read_text(encoding="utf8") + f"""
open ORProof.RealBounds
set_option maxHeartbeats 2000000
def domain : Set ℝ := {domain_expr}
def objective (x : ℝ) := {f}
def fromCoefficients (x : ℝ) := horner x [{raw}]
theorem coefficientsAgree : fromCoefficients = objective := by
  funext x
  simp only [fromCoefficients, horner, objective]
  ring
def gap (x : ℝ) := {diff}
theorem attained : {p} ∈ domain ∧ objective {p} = {v} := by
  norm_num [domain, objective]
"""
    if review["model"]["convexity"] == "required":
        c, b, a = map(literal, (cs + [Fraction(0)] * 2)[:3])
        code += "theorem convexity : ConvexOn ℝ domain objective := by\n"
        if lo == hi and lo is not None:
            code += f"""  refine ⟨{convex}, ?_⟩
  intro x hx y hy u w _ _ eq
  have ex := le_antisymm hx.2 hx.1
  have ey := le_antisymm hy.2 hy.1
  rw [ex, ey, ← add_smul, eq, one_smul, ← add_smul, eq, one_smul]
"""
        else:
            code += f"""  have eq : objective = fun x => {a}*x^2 + {b}*x + {c} := by funext; unfold objective; ring
  rw [eq]
  apply ORProof.RealBounds.curvature ({convex})
  norm_num
"""
        names.append("convexity")
    if pieces is not None:
        left, right = bounds(lo, hi)
        for i, row in enumerate(pieces):
            code += piece_proof(i, row)
            names.append(f"piece{i}")
        if pieces:
            proof = f"piece{len(pieces)-1}"
            for i in reversed(range(len(pieces)-1)):
                t = literal(number(pieces[i]["interval"][1]))
                proof = f"(stitch {t} piece{i} {proof})"
            code += f"""theorem allPieces : ∀ x : ℝ, {left} → {right} → 0 ≤ gap x :=
  {proof}
theorem bound : ∀ x ∈ domain, 0 ≤ gap x := by
  intro x hx
  exact allPieces x {args}
"""
            names.append("allPieces")
        else:
            code += """theorem bound : ∀ x ∈ domain, 0 ≤ gap x := by
  intro x hx
  rw [le_antisymm hx.2 hx.1]
  norm_num [gap, objective]
"""
        code += f"""theorem optimum : {order} (objective '' domain) {v} :=
  ORProof.RealBounds.{rule} attained.1 attained.2 bound
theorem originalOptimum : {order} (fromCoefficients '' domain) {v} := by
  rw [coefficientsAgree]
  exact optimum
"""
        names.extend(["bound", "optimum", "originalOptimum"])
    verdict = None
    if candidate is not None:
        z = literal(number(candidate["point"]))
        y = number(review["result"]["value"])
        slope = literal(number(review["result"]["derivative"]))
        deriv = f"(hasDerivAt_const {z} {literal(cs[0])})"
        for i, c in terms:
            deriv = f"({deriv}.add ((hasDerivAt_pow {i} {z}).const_mul {c}))"
        code += f"""theorem candidateValue : {z} ∈ domain ∧ objective {z} = {literal(y)} := by
  norm_num [domain, objective]
theorem candidateSlope : HasDerivAt objective {slope} {z} := by
  convert {deriv} using 1 <;> norm_num
"""
        names.extend(["candidateValue", "candidateSlope"])
        if review["result"]["stationary"]:
            code += f"""theorem stationary : deriv fromCoefficients {z} = 0 := by
  rw [coefficientsAgree]
  exact candidateSlope.deriv
"""
            names.append("stationary")
        better = value < y if minimize else value > y
        if better:
            code += f"""theorem refuted : ¬ {order} (objective '' domain) (objective {z}) := by
  intro best
  have bad := best.2 (show objective {p} ∈ objective '' domain from ⟨_, attained.1, rfl⟩)
  norm_num [objective] at bad
"""
            names.append("refuted")
            verdict = "refuted"
        elif y == value and pieces is not None:
            code += f"""theorem candidateOptimal : {order} (objective '' domain) (objective {z}) := by
  rw [candidateValue.2]
  exact optimum
"""
            names.append("candidateOptimal")
            verdict = "proved"
        else:
            verdict = "open"
    code += "".join(f"run_cmd ORProof.audit `{n}\n" for n in names)
    return code, names, verdict
