"""Find nonnegative integral affine potentials. Only Lean can validate a proposal."""
from core.math import Diagnostic
from core.revision import require


def synthesize(rows, width, inputs):
    """Each row is a guarded lower bound on a scalar product with the unknown weights."""
    import z3
    weights = [z3.Int(f"w{i}") for i in range(width)]
    train = z3.Optimize()
    train.set(timeout=4000)
    train.add(*[x >= 0 for x in weights])
    # Minimize the sum first. Minimizing slope alone can keep fitting larger
    # finite prefixes of an unbounded input by increasing the constant forever.
    train.minimize(z3.Sum(weights))
    train.minimize(z3.Sum(weights[1:1+inputs]))
    for x in weights:
        train.minimize(x)
    for _ in range(64):
        status = train.check()
        require(status == z3.sat, "E_PROOF", "/potential", "affine bound candidate", str(status))
        m = train.model()
        coeff = [m.eval(x).as_long() for x in weights]
        require(all(0 <= x <= 10**9 for x in coeff), "E_BUDGET", "/weights",
                "bounded natural coefficients", "out of bounds")
        added = 0
        for guard, values, lower in rows:
            verify = z3.Solver()
            verify.set(timeout=2000)
            verify.add(guard, sum(coeff[i]*v for i,v in values.items()) < lower)
            status = verify.check()
            if status == z3.unsat:
                continue
            require(status == z3.sat, "E_PROOF", "/potential", "resolved search", str(status))
            witness = verify.model()
            lhs = sum(weights[i]*witness.eval(v, model_completion=True).as_long() for i,v in values.items())
            train.add(lhs >= lower)
            added += 1
        if not added:
            return coeff
    raise Diagnostic("E_BUDGET", "/potential", "converged within 64 rounds", "open")
