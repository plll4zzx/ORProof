"""Decode an untrusted backend record. Only host-side checks can issue evidence."""
from fractions import Fraction
from math import isfinite
import re

from core.math import Diagnostic, canonical, fields, identity, scalar
from core.search.boxes import Ledger
from core.search.intervals import Interval, enclose
from core.search.proofs import bundle, replay as replay_regions
from core.search.relaxation import verify_step
from .model import prepare

RAW = "orproof.backend-response.v1"
CERT = "orproof.backend-certificate.v1"
REPORT = "orproof.backend-report.v1"


def scope(model, unit):
    if type(unit) is not str or not unit.strip():
        raise Diagnostic("E_UNIT", "/unit", "nonempty objective unit", unit)
    return dict(instance=model.mapping["instance"], mapping=model.id, unit=unit)


def _value(x, mode, path):
    if mode == "interval":
        if type(x) is not list or len(x) != 2:
            raise Diagnostic("E_INTERVAL", path, "closed rational interval", x)
        lo, hi = (scalar("Rat", v, f"{path}/{j}") for j, v in enumerate(x))
        if lo > hi:
            raise Diagnostic("E_INTERVAL", path, "ordered endpoints", x)
        return Interval(lo, hi)
    if mode == "binary64":
        if (type(x) is not str or len(x) > 128
                or not re.fullmatch(r"[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?", x)
                or not isfinite(float(x))):
            raise Diagnostic("E_FLOAT", path, "finite binary64 decimal string", x)
        v = Fraction.from_float(float(x))
    else:
        v = scalar("Rat", x, path)
    return Interval(v, v)


def _residuals(layout, values):
    """Conservative envelopes evaluated in the original coordinates and row units."""
    env = {**layout.constants, **layout.unpack(values)}
    rows = []

    def visit(term):
        if term.op == "and":
            for child in term.args:
                visit(child)
            return
        a, b = (enclose(t, env, layout.spend) for t in term.args)
        gap = a.hi - b.lo
        violation = max(0, gap, b.hi - a.lo if term.op == "==" else 0)
        holds = violation == 0 and (term.op != "<" or gap < 0)
        rows.append(dict(path=term.path, rule=term.op, upper=violation, holds=holds))

    for term in layout.instance.problem.constraints:
        visit(term)
    for i, (v, (lo, hi)) in enumerate(zip(values, layout.root)):
        violation = max(0, lo-v.lo, v.hi-hi)
        rows.append(dict(path=f"/box/{i}", rule="domain", upper=violation, holds=violation == 0))
    bound = max((r["upper"] for r in rows), default=0)
    for row in rows:
        row["upper"] = canonical(row["upper"])
    cost = enclose(layout.instance.problem.objective, env, layout.spend)
    return dict(rows=rows, maximum=canonical(bound), objective=canonical([cost.lo, cost.hi]))


def _recover(instance, model, raw, tol, scale):
    entries = raw["values"]
    if entries is None:
        return dict(status="absent"), None
    if type(entries) is not list or len(entries) != len(model.box):
        raise Diagnostic("E_DIMENSION", "/values", len(model.box), "wrong number of columns")
    layout = Ledger(instance).layout
    values, coordinates, errors = [], [], []
    for i, (item, (lo, _)) in enumerate(zip(entries, model.box)):
        v = _value(item, raw["precision"], f"/values/{i}")
        x = Interval(lo+scale*v.lo, lo+scale*v.hi)
        values.append(x)
        n = round(x.lo)
        coordinates.append(n)
        errors.append(max(abs(x.lo-n), abs(x.hi-n)))
    error = max(errors, default=0)
    result = dict(decoded=canonical([(v.lo, v.hi) for v in values]),
                  before=_residuals(layout, values), max_distance=canonical(error))
    if error > tol:
        return dict(result, status="unknown", reason="outside_single_integer_tolerance"), None
    # No clamping. This is a new decision, even when tolerance admitted the input.
    candidate = layout.unpack(coordinates)
    result.update(candidate=candidate, rounded=bool(error),
                  after=_residuals(layout, [Interval(x, x) for x in coordinates]))
    try:
        checked = instance.evaluate(candidate)
    except Diagnostic as exc:
        if exc.code != "E_DOMAIN":
            raise
        return dict(result, status="rejected", diagnostic=exc.record()), None
    result.update(constraints=list(checked.constraints), objective=canonical(checked.objective))
    if not checked.feasible:
        return dict(result, status="rejected", reason="original_constraints"), None
    return dict(result, status="feasible"), candidate


def audit(instance, raw, *, unit="cost"):
    """Preserve solver observations separately from a verified primal and/or dual."""
    model = prepare(instance)
    expected = scope(model, unit)
    fields(raw, "/response", ("schema", "scope", "backend", "status", "precision", "scale",
                              "tolerance", "values", "objective", "bound", "dual", "details"))
    if raw["schema"] != RAW or raw["scope"] != expected:
        raise Diagnostic("E_SCOPE", "/response", [RAW, expected], [raw["schema"], raw["scope"]])
    fields(raw["backend"], "/backend", ("name", "version"))
    for key, v in {**raw["backend"], "status": raw["status"]}.items():
        if type(v) is not str or not v.strip():
            raise Diagnostic("E_TYPE", "/"+key, "nonempty string", v)
    if type(raw["details"]) is not dict:
        raise Diagnostic("E_TYPE", "/details", "object", raw["details"])
    if raw["precision"] not in ("exact", "interval", "binary64"):
        raise Diagnostic("E_PRECISION", "/precision", ["exact", "interval", "binary64"], raw["precision"])
    tol = scalar("Rat", raw["tolerance"], "/tolerance")
    scale = scalar("Rat", raw["scale"], "/scale")
    if not 0 <= tol < Fraction(1, 2) or scale <= 0:
        raise Diagnostic("E_RANGE", "/response", "0 <= tolerance < 1/2 and scale > 0",
                         [raw["tolerance"], raw["scale"]])
    for key in ("objective", "bound"):
        if raw[key] is not None:
            _value(raw[key], raw["precision"], "/"+key)
    recovery, point = _recover(instance, model, raw, tol, scale)
    dual = dict(status="absent")
    region = proof = None
    if raw["dual"] is not None:
        step = model.step(dict(dual=raw["dual"]))
        try:
            checked = verify_step(instance, step)
        except Diagnostic as exc:
            if exc.code not in ("E_TYPE", "E_DIMENSION", "E_DUAL", "E_ZERO", "E_UNKNOWN", "E_MISSING"):
                raise
            dual = dict(status="rejected", diagnostic=exc.record())
        else:
            dual = dict(status="checked", transfer=checked.record())
            steps = [step] if point is None else [step, dict(rule="point", point=point)]
            proof = bundle(instance, steps, 0)
            region = replay_regions(instance, proof)
            if region["complete"]:
                proof["close"] = True
                region = replay_regions(instance, proof)
    bounds = dict(lower=None, upper=None)
    conclusion = "unknown"
    if point is not None:
        conclusion = "feasible"
        bounds["upper" if model.sign == 1 else "lower"] = recovery["objective"]
    if region:
        bounds = region["bounds"]
        conclusion = region["conclusion"] if point is not None else "bound"
    cert = dict(schema=CERT, response=raw, response_id=identity(RAW, raw))
    return dict(schema=REPORT, status="instance_checked" if conclusion != "unknown" else "unknown",
                scope=expected, trust="python_exact", certificate=cert, recovery=recovery,
                dual=dual, point=point, bounds=bounds, conclusion=conclusion, proof=proof,
                objective=recovery["objective"] if point is not None else None, family="open")


def replay(instance, certificate, *, unit="cost"):
    fields(certificate, "/certificate", ("schema", "response", "response_id"))
    if certificate["schema"] != CERT or certificate["response_id"] != identity(RAW, certificate["response"]):
        raise Diagnostic("E_SCOPE", "/certificate", "intact backend record", "mismatch")
    return audit(instance, certificate["response"], unit=unit)
