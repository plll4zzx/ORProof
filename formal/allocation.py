"""Independent Lean check of a lexicographic claim in the original integer model."""
from dataclasses import replace
import subprocess

from core.math import Diagnostic
from core.search.boxes import Ledger
from .kernel import ROOT, audited_module, build, check_module, digest
from .relaxation import _coordinates, _original


def render(root, lower=None, answer=None):
    instance = root.instance
    box = Ledger(instance).layout.root
    if len(root.secondary) != 1 or instance.problem.direction != "minimize" or not box:
        raise Diagnostic("E_SCOPE", "/objective", "two integer minimization objectives", root.id)
    cost, predicates = _original(instance, box)
    secondary = replace(instance.problem, objective=root.secondary[0])
    moved, _ = _original(replace(instance, problem=secondary), box)
    if cost.denominator != 1 or moved.denominator != 1:
        raise Diagnostic("E_TYPE", "/objective", "integer costs", "fractions")
    source = f"""import ORProof.Audit
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

abbrev Assignment := Nat → Int
def allowed (x : Assignment) : Prop := {" ∧ ".join(predicates + ["True"])}
def cost (x : Assignment) : Int := {cost.numerator}
def moved (x : Assignment) : Int := {moved.numerator}
"""
    names = []
    if lower is None and answer is not None:
        checked = root.evaluate(answer)
        if not checked["feasible"]:
            raise Diagnostic("E_RECOVERY", "/answer", "original feasible", checked)
        c, d = checked["score"]
        source += _coordinates("chosen", answer["x"])
        source += f"""
theorem originalFeasible : allowed chosen ∧ cost chosen = {c} ∧ moved chosen = {d} := by
  unfold allowed
  decide
"""
        names.append("originalFeasible")
    elif lower is None:
        source += """
theorem impossible (x : Assignment) (hx : allowed x) : False := by
  simp [allowed] at hx
  omega
"""
        names.append("impossible")
    else:
        if type(lower) not in (tuple, list) or len(lower) != 2 or any(type(x) is not int for x in lower):
            raise Diagnostic("E_TYPE", "/lower", "integer pair", lower)
        c, d = lower
        # Bound each positive deviation by a fresh variable. Instantiation below
        # must reduce definitionally to the independently translated second term.
        baseline = dict(instance.parameters)["baseline"]
        extras = " + ".join(f"y {j}" for j in range(len(box)))
        support = " ∧ ".join(f"(0 ≤ y {j} ∧ x {j} - {v} ≤ y {j})" for j, v in enumerate(baseline))
        source += _coordinates("base", baseline)
        source += f"""
def extra (x : Assignment) : Assignment := fun j => max 0 (x j - base j)
theorem linearLower (x y : Assignment) (hx : allowed x) (hy : {support}) :
    {c} < cost x ∨ ({c} = cost x ∧ {d} ≤ {extras}) := by
  simp [allowed] at hx
  unfold cost
  omega

theorem originalLower (x : Assignment) (hx : allowed x) :
    {c} < cost x ∨ ({c} = cost x ∧ {d} ≤ moved x) := by
  apply linearLower x (extra x) hx
  simp [extra, base, Int.le_max_left, Int.le_max_right]
"""
        names.extend(["linearLower", "originalLower"])
        if answer is not None:
            checked = root.evaluate(answer)
            if not checked["feasible"] or checked["score"] != tuple(lower):
                raise Diagnostic("E_RECOVERY", "/answer", lower, checked)
            source += _coordinates("chosen", answer["x"])
            source += f"""
theorem originalOptimal : allowed chosen ∧ cost chosen = {c} ∧ moved chosen = {d} ∧
    ∀ x, allowed x → cost chosen < cost x ∨ (cost chosen = cost x ∧ moved chosen ≤ moved x) := by
  have hc : cost chosen = {c} := by decide
  have hd : moved chosen = {d} := by decide
  refine ⟨by unfold allowed; decide, hc, hd, ?_⟩
  rw [hc, hd]
  exact originalLower
"""
            names.append("originalOptimal")
    return source + "".join(f"run_cmd ORProof.audit `{name}\n" for name in names), names


def verify(root, lower=None, answer=None):
    source, names = render(root, lower, answer)
    evidence = dict(root=root.id, declarations=names, target_sha256=digest(source), target_source=source,
                    translation="trusted", scope="instance")
    try:
        version = build(ROOT)
        status, axioms, log = audited_module(ROOT, source, names, backend=check_module)
    except (OSError, RuntimeError, subprocess.TimeoutExpired) as exc:
        return dict(evidence, status="unknown", detail=str(exc))
    return dict(evidence, status=status, toolchain=version, axioms=axioms, log="" if status == "accepted" else log)
