"""Ask for an exact primal/dual pair. Nothing about a solver status proves optimality."""
from time import perf_counter_ns

from core.backends.discrete import _rational
from core.math import Diagnostic, canonical, identity
from core.math.linear import check


def proposal(lp, timeout_ms=10000):
    if type(timeout_ms) is not int or not 0 <= timeout_ms <= 2**31-1:
        raise Diagnostic("E_BUDGET", "/timeout_ms", "nonnegative 31-bit milliseconds", timeout_ms)
    start = perf_counter_ns()
    deadline = start+timeout_ms*1_000_000
    record = dict(schema="orproof.lp-pair.v1", model=identity("lp", lp.record()), timeout_ms=timeout_ms,
                  calls=0, backend="z3", version=None, witness=None)

    def finish(status, **fields):
        return dict(record, status=status, elapsed_ns=perf_counter_ns()-start, **fields)

    if not timeout_ms:
        return finish("budget_exhausted")
    try:
        import z3
    except (ImportError, OSError):
        return finish("unavailable")
    try:
        record["version"] = z3.get_version_string()
        solver = z3.SolverFor("QF_LRA")
        x = [z3.Real(f"x{i}") for i in range(len(lp.costs))]
        y = [z3.Real(f"y{i}") for i in range(len(lp.rhs))]

        def dot(coeff, vector):
            return sum((z3.Q(a.numerator, a.denominator)*v for a,v in zip(coeff, vector) if a),
                       z3.RealVal(0))

        for v in (*x, *y):
            solver.add(v >= 0)
        for row, rhs in zip(lp.matrix, lp.rhs):
            solver.add(dot(row, x) >= z3.Q(rhs.numerator, rhs.denominator))
        for j, c in enumerate(lp.costs):
            solver.add(dot((row[j] for row in lp.matrix), y) <= z3.Q(c.numerator, c.denominator))
        # The offset is common to both objective values.
        solver.add(dot(lp.costs, x) == dot(lp.rhs, y))
        ms = (deadline-perf_counter_ns())//1_000_000
        if ms <= 0:
            return finish("budget_exhausted")
        solver.set(timeout=ms)
        record.update(calls=1, solver_budget_ms=ms)
        result = solver.check()
        if result != z3.sat:
            return finish("no_pair", backend_status=str(result))

        def values(variables):
            return canonical([_rational(z3, solver.model().eval(v, model_completion=True))
                              for v in variables])

        witness = dict(primal=values(x), dual=values(y))
        checked = check(lp, witness, need_dual=True)
        if checked.upper != checked.lower:
            return finish("unverified")
        if perf_counter_ns() > deadline:
            return finish("budget_exhausted")
        return finish("candidate", witness=witness)
    except (z3.Z3Exception, Diagnostic) as exc:
        return finish("backend_error", error=str(exc))
