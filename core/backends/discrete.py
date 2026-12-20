"""Optional Z3 optimization adapter. Its answers have no proof authority."""
from contextlib import contextmanager
from contextvars import ContextVar
from fractions import Fraction
from time import perf_counter_ns

from core.math import Diagnostic, canonical
from .model import estimate, prepare
from .numeric import RAW, scope

CAPABILITIES = dict(name="z3-optimize", variables="bounded_integer", constraints="static_affine",
                    precision="exact", incremental=False, cancellation="solver_timeout",
                    evidence=["integer_candidate", "rational_lp_dual"])

_observer = ContextVar("discrete_observer", default=None)


@contextmanager
def observe_solves():
    """Isolate measured backend work from the mathematical receipt and other callers."""
    rows = []
    token = _observer.set(rows)
    try:
        yield rows
    finally:
        _observer.reset(token)


def _rational(z3, value):
    if z3.is_int_value(value):
        return Fraction(value.as_long())
    if z3.is_rational_value(value):
        return Fraction(value.numerator_as_long(), value.denominator_as_long())
    raise Diagnostic("E_BACKEND", "/value", "rational", str(value))


def _build(z3, lp, dual):
    opt = z3.Optimize()

    def q(x):
        return z3.IntVal(x.numerator) if x.denominator == 1 else z3.Q(x.numerator, x.denominator)

    def linear(coeffs, variables):
        return sum((q(a)*v for a, v in zip(coeffs, variables) if a), z3.IntVal(0))

    if dual:
        vs = [z3.Real(f"y{i}") for i in range(len(lp.rhs))]
        for j, c in enumerate(lp.costs):
            opt.add(linear((row[j] for row in lp.matrix), vs) <= q(c))
        objective = q(lp.offset) + linear(lp.rhs, vs)
        handle = opt.maximize(objective)
    else:
        vs = [z3.Int(f"z{i}") for i in range(len(lp.costs))]
        for row, b in zip(lp.matrix, lp.rhs):
            opt.add(linear(row, vs) >= q(b))
        objective = q(lp.offset) + linear(lp.costs, vs)
        handle = opt.minimize(objective)
    for v in vs:
        opt.add(v >= 0)
    return opt, vs, objective, handle


def _run(z3, model, dual, deadline):
    start = perf_counter_ns()
    info = dict(status="budget_exhausted", calls=0, build_ns=0, solve_ns=0)
    rows = _observer.get()
    if rows is not None:
        rows.append(info)
    if start >= deadline:
        return info, None
    try:
        opt, vs, objective, handle = _build(z3, model.lp, dual)
        ready = perf_counter_ns()
        info["build_ns"] = ready-start
        ms = (deadline-ready)//1000000
        if ms <= 0:
            return info, None
        opt.set(timeout=ms)
        info.update(calls=1, timeout_ms=ms)
        status = opt.check()
        info.update(status=str(status), solve_ns=perf_counter_ns()-ready)
        if status == z3.unknown:
            info.update(reason=opt.reason_unknown())
        if status != z3.sat:
            return info, None
        assignment = opt.model()
        values = [_rational(z3, assignment.eval(v, model_completion=True)) for v in vs]
        value = _rational(z3, assignment.eval(objective, model_completion=True))
        info.update(objective=canonical(model.sign*value), lower=str(handle.lower()), upper=str(handle.upper()))
        return info, canonical(values)
    except (z3.Z3Exception, Diagnostic) as exc:
        info.update(error=str(exc))
        if info["status"] == "budget_exhausted":
            info["status"] = "backend_error"
        return info, None


def solve(instance, *, unit="cost", timeout_ms=10000, dual=True):
    """Request two separate witnesses within one solver budget, without trusting either."""
    if type(timeout_ms) is not int or not 0 <= timeout_ms <= 2147483647:
        raise Diagnostic("E_BUDGET", "/timeout_ms", "nonnegative 31-bit milliseconds", timeout_ms)
    start = perf_counter_ns()
    model = prepare(instance)
    host = scope(model, unit)
    details = dict(timeout_ms=timeout_ms, conversion_ns=perf_counter_ns()-start, calls=0,
                   size=estimate(instance), nonzeros=sum(bool(x) for row in model.lp.matrix for x in row))
    raw = dict(schema=RAW, scope=host, backend=dict(name=CAPABILITIES["name"], version="unavailable"),
               status="unavailable", precision="exact", scale=1, tolerance=0,
               values=None, objective=None, bound=None, dual=None, details=details)
    try:
        import z3
    except (ImportError, OSError) as exc:
        details.update(error=str(exc))
        return raw
    raw["backend"]["version"] = z3.get_version_string()
    deadline = start+timeout_ms*1000000
    info, values = _run(z3, model, False, deadline)
    details.update(integer=info, calls=info["calls"])
    raw.update(status=info["status"], values=values, objective=info.get("objective"))
    if dual and values is not None:
        other, witness = _run(z3, model, True, deadline)
        details["calls"] += other["calls"]
        details["relaxation_dual"] = other
        raw.update(dual=witness, bound=other.get("objective"))
    details["elapsed_ns"] = perf_counter_ns()-start
    return raw
