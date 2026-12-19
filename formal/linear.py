"""Render checked affine combinations, keeping row validity separate from arithmetic."""


def _expression(row, scale):
    terms = [f"({int(scale*row.constant)} : Int)"]
    for key, coefficient in row.terms:
        if key == "base":
            key = "B"
        terms.append(f"({int(scale*coefficient)} : Int) * (x.{key} : Int)")
    return "("+" + ".join(terms)+")"


def branch_proof(branch, checked):
    # The scheduling coordinates come only from the host's typed projection.
    lines = ["intro x branch hx", "simp only [region, branch, common] at hx"]
    active = []
    for i, (row, d, w) in enumerate(zip(branch.rows, checked["rows"], checked["weights"])):
        term = _expression(row, d)
        lines.append(f"have row{i} : 0 ≤ {term} := by omega")
        if w:
            active.append((i, w, term))
    lines.append("have sum0 := Int.le_refl 0")
    expr = "(0 : Int)"
    for k, (i, w, term) in enumerate(active):
        lines.append(f"have sum{k+1} := Int.add_nonneg "
                     f"(Int.mul_nonneg (show (0 : Int) ≤ {w} by decide) row{i}) sum{k}")
        expr = f"({w} * {term} + {expr})"
    # Clear the region before checking the identity. The source inequalities may
    # justify individual rows but must not hide a missing multiplier.
    clear = ["branch", "hx", *(f"row{i}" for i in range(len(branch.rows))),
             *(f"sum{i}" for i in range(len(active)))]
    lines.extend(["clear "+" ".join(clear),
                  f"have eq : {expr} = {checked['scale']} * (-abstractGap x) := by",
                  f"  clear sum{len(active)}", "  unfold abstractGap", "  omega",
                  f"rw [eq] at sum{len(active)}", "omega"])
    return "\n  ".join(lines)
