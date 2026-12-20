"""Prove the recovered decision and, separately, any independently certified bound."""
from math import lcm
import subprocess

from core.backends import replay
from core.backends.numeric import _value
from core.math import Diagnostic, scalar
from core.search.relaxation import derive, verify_step
from .kernel import ROOT, audited_module, build, check_module, digest, lake
from .relaxation import _coordinates, _original, _scaled, _source


def _rat(value):
    return scalar("Rat", value, "/numeric")


def _recovery(report, model):
    point = report["point"]
    raw = report["certificate"]["response"]
    tol = _rat(raw["tolerance"])
    scale = _rat(raw["scale"])
    equations = [f"0 < ({scale.numerator} : Int)"]
    values = []
    for j, (col, pair) in enumerate(zip(model.mapping["columns"], report["recovery"]["decoded"])):
        v = point[col["name"]]
        values.append(v if col["index"] is None else v[col["index"]])
        lo, hi = map(_rat, pair)
        observed = _value(raw["values"][j], raw["precision"], f"/values/{j}")
        unit = lcm(tol.denominator, lo.denominator, hi.denominator,
                   scale.denominator * observed.lo.denominator,
                   scale.denominator * observed.hi.denominator)
        a, b, t = (_scaled(x, unit) for x in (lo, hi, tol))
        for decoded, endpoint in ((a, observed.lo), (b, observed.hi)):
            factor = unit // (scale.denominator * endpoint.denominator)
            equations.append(f"({decoded} : Int) = {unit} * ({col['shift']} : Int) + "
                             f"{factor} * {scale.numerator} * ({endpoint.numerator} : Int)")
        equations.append(f"({a} ≤ ({b} : Int) ∧ 0 ≤ ({t} : Int) ∧ 2 * ({t} : Int) < {unit} ∧ "
                         f"{unit} * recovered {j} - {t} ≤ {a} ∧ {b} ≤ {unit} * recovered {j} + {t})")
    return (_coordinates("recovered", values) + "\ntheorem recoveryOK : "
            + " ∧ ".join(equations) + " := by\n  decide\n")


def render(instance, report):
    model = derive(instance)
    if report["proof"]:
        transfer = verify_step(instance, report["proof"]["steps"][0])
        source, names, scale = _source(instance, transfer)
    else:
        cost, predicates = _original(instance, model.box)
        scale, names = cost.denominator, []
        source = f"""import ORProof.Audit
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
abbrev Assignment := Nat → Int
def original (x : Assignment) : Prop := {" ∧ ".join(predicates + ["True"])}
def normalized (x : Assignment) : Int := ({model.sign} : Int) * {cost.scaled(scale)}
"""
    if report["point"] is None:
        return source, names, scale
    value = _scaled(_rat(report["objective"])*model.sign, scale)
    source += _recovery(report, model)
    source += f"""
theorem recoveredFeasible : original recovered ∧ normalized recovered = ({value} : Int) := by
  unfold original normalized
  decide
"""
    extra = ["recoveryOK", "recoveredFeasible"]
    if report["conclusion"] == "optimal":
        source += """
theorem recoveredOptimal (x : Assignment) (hx : original x) :
    normalized recovered ≤ normalized x := by
  rw [recoveredFeasible.2]
  have h := checkedNode x hx
  unfold normalized
  omega
"""
        extra.append("recoveredOptimal")
    source += "".join(f"run_cmd ORProof.audit `{name}\n" for name in extra)
    return source, names+extra, scale


def verify(instance, certificate, *, unit="cost"):
    report = replay(instance, certificate, unit=unit)
    if report["conclusion"] == "unknown":
        return dict(status="unknown", reason="no_checked_evidence")
    try:
        source, names, scale = render(instance, report)
    except Diagnostic as exc:
        if exc.code not in ("E_BUDGET", "E_ENCODING"):
            raise
        return dict(status="unknown", diagnostic=exc.record())
    proof = dict(scope=report["scope"], conclusion=report["conclusion"], scale=scale,
                 declarations=names, target_source=source, target_sha256=digest(source),
                 translation="trusted", backend_status="untrusted")
    try:
        version = build(ROOT)
        if report["proof"]:
            built = lake(ROOT, "build", "ORProof.Dual")
            if built.returncode:
                raise RuntimeError(built.stdout)
        status, axioms, log = audited_module(ROOT, source, names, backend=check_module)
    except (OSError, RuntimeError, subprocess.TimeoutExpired) as exc:
        return dict(proof, status="unknown", reason="kernel_unavailable", detail=str(exc))
    return dict(proof, status="kernel_evidence_checked" if status == "accepted" else status,
                toolchain=version, axioms=axioms, log="" if status == "accepted" else log)
