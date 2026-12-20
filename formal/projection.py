"""Generate exact rational envelope theorems over integer numerators and positive denominators."""
from math import lcm
import subprocess

from core.math import scalar
from .kernel import ROOT, audited_module, build, check_module, digest


def _rat(x):
    return scalar("Rat", x, "/envelope")


def _interval(pair):
    a, b = map(_rat, pair)
    return (f"({a.numerator} * d ≤ {a.denominator} * t ∧ "
            f"{b.denominator} * t ≤ {b.numerator} * d)")


def _compare(line, level, upper):
    slope, gap = _rat(line["slope"]), _rat(line["intercept"])-level
    scale = lcm(slope.denominator, gap.denominator)
    expr = f"({int(slope*scale)} * t + {int(gap*scale)} * d)"
    return f"({expr} ≤ 0)" if upper else f"(0 ≤ {expr})"


def render(checked):
    """Only use projections after host-side exact row and coverage replay."""
    info = checked["result"]
    level = _rat(info["minimum"])
    target = _rat(checked["input"]["target"])
    lines = [entry["upper"] for entry in checked["projections"].values()]

    def comparisons(bound, upper):
        outer, inner = (" ∧ ", " ∨ ") if upper else (" ∨ ", " ∧ ")
        return outer.join("("+inner.join(_compare(line, bound, upper) for line in group)+")"
                          for group in lines)

    domain = _interval(checked["input"]["domain"])
    feasible = " ∨ ".join(_interval(pair) for pair in info["sufficient"]) or "False"
    t = _rat(info["parameter"])
    names = ["parameterSet", "envelopeFloor", "envelopeWitness"]
    source = f"""import ORProof.Audit
set_option maxHeartbeats 3000000

theorem parameterSet (t d : Int) (hd : 0 < d) (ht : {domain}) :
    ({comparisons(target, True)}) ↔ ({feasible}) := by
  omega

theorem envelopeFloor (t d : Int) (hd : 0 < d) (ht : {domain}) :
    {comparisons(level, False)} := by
  omega

theorem envelopeWitness :
    let t : Int := {t.numerator}
    let d : Int := {t.denominator}
    0 < d ∧ {domain} ∧ ({comparisons(level, True)}) := by
  decide

"""
    if info["fits"]:
        names.append("requestedRatio")
        source += f"""theorem requestedRatio (c b : Nat)
    (h : {level.denominator} * c ≤ {level.numerator} * b) :
    {target.denominator} * c ≤ {target.numerator} * b := by
  omega

"""
    source += "".join(f"run_cmd ORProof.audit `{name}\n" for name in names)
    return source, names


def verify(checked):
    source, names = render(checked)
    result = dict(scope="projected_upper_envelope", projection=checked["problem"],
                  declarations=names, target_source=source, target_sha256=digest(source),
                  translation="trusted")
    try:
        version = build(ROOT)
        status, axioms, log = audited_module(ROOT, source, names, backend=check_module)
    except (OSError, RuntimeError, subprocess.TimeoutExpired) as exc:
        return dict(result, status="unknown", detail=str(exc))
    return dict(result, status="kernel_envelope_checked" if status == "accepted" else status,
                axioms=axioms, toolchain=version, log="" if status == "accepted" else log)
