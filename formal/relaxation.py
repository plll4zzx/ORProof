"""Generate an integer proof of rational weak duality and the original node bound."""
from math import lcm
import subprocess

from core.math import Diagnostic, canonical
from core.search.boxes import Ledger
from core.search.relaxation import verify_step
from .analysis import Encoder, Number
from .kernel import ROOT, audited_module, build, check_module, digest, lake


def _scaled(value, scale):
    n = value * scale
    if n.denominator != 1:
        raise Diagnostic("E_ENCODING", "/scale", "positive common denominator", scale)
    return n.numerator


def _linear(coefficients, offset, scale):
    terms = [f"({_scaled(a, scale)} : Int) * z {i}" for i, a in enumerate(coefficients) if a]
    terms.append(f"({_scaled(offset, scale)} : Int) * t")
    return "(" + " + ".join(terms) + ")"


def _coordinates(name, values):
    items = "".join(f"  | {i} => {v}\n" for i, v in enumerate(values))
    return f"def {name} : Assignment\n{items}  | _ => 0\n"


def _original(instance, box):
    # Encode the original typed terms independently of the coefficient compiler.
    env = {}
    for d in instance.problem.decisions:
        size = getattr(d.kind, "size", None)
        if isinstance(size, str):
            size = dict(instance.parameters)[size]
        env[d.name] = d.domain[0] if size is None else [d.domain[0]] * size
    encoder = Encoder(instance, env)
    i = 0
    for key, slot in encoder.variables.items():
        if isinstance(slot, tuple):
            encoder.variables[key] = tuple(Number(f"(x {j})") for j in range(i, i+len(slot)))
            i += len(slot)
        else:
            encoder.variables[key] = Number(f"(x {i})")
            i += 1
    cost = encoder.emit(instance.problem.objective)
    predicates = [f"({lo} ≤ x {j} ∧ x {j} ≤ {hi})" for j, (lo, hi) in enumerate(box)]
    predicates += [f"({encoder.emit(term)} = true)" for term in instance.problem.constraints]
    return cost, predicates


def _source(instance, transfer):
    """Only generated identifiers and checked integer literals reach Lean."""
    model, checked = transfer.model, transfer.checked
    lp, box = model.lp, model.box
    if len(lp.rhs) > 128:
        raise Diagnostic("E_BUDGET", "/relax/rows", 128, len(lp.rhs))
    cost, predicates = _original(instance, box)
    rows = []
    units = []
    for a, b in zip(lp.matrix, lp.rhs):
        unit = lcm(b.denominator, *(v.denominator for v in a))
        rows.append(_linear(a, -b, unit))
        units.append(unit)
    scale = lcm(cost.denominator, lp.offset.denominator, checked.lower.denominator,
                *(v.denominator for v in lp.costs + checked.slack),
                *(d * y.denominator for d, y in zip(units, checked.dual)))
    lower = _scaled(checked.lower, scale)
    objective = _linear(lp.costs, lp.offset, scale)
    # Each cleared row is multiplied by S*y_i/d_i, and each variable by its dual slack.
    terms = rows + [f"(z {j})" for j in range(len(box))]
    weights = [_scaled(y / d, scale) for y, d in zip(checked.dual, units)]
    weights += [_scaled(v, scale) for v in checked.slack]
    inequalities = [f"0 ≤ {term}" for term in terms]
    gap, proof = "(0 : Int)", "have cert0 := Int.le_refl 0\n"
    for j, (multiplier, term) in enumerate(zip(weights, terms)):
        gap = f"({multiplier} * {term} + {gap})"
        proof += f"  have cert{j+1} := accumulate {multiplier} (by decide) h{j} cert{j}\n"
    names = ["gapIdentity", "lpBound", "mapOK", "transferred", "checkedNode"]
    cases = ", ".join([f"h{i}" for i in range(len(terms))] + ["_"])
    unpack = f"obtain ⟨{cases}⟩ := hz" if terms else "clear hz"
    bound = transfer.bound
    if model.integral:
        raw, limit = cost.numerator, int(bound)
    else:
        raw, limit = cost.scaled(scale), _scaled(bound, scale)
    conclusion = f"({limit} : Int) ≤ {raw}" if model.sign == 1 else f"{raw} ≤ ({limit} : Int)"
    source = f"""import ORProof.Dual
import ORProof.Audit
open ORProof.Dual
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

abbrev Assignment := Nat → Int
{_coordinates("shift", [lo for lo, _ in box])}
def original (x : Assignment) : Prop := {" ∧ ".join(predicates + ["True"])}
def normalized (x : Assignment) : Int := ({model.sign} : Int) * {cost.scaled(scale)}
def move (x : Assignment) : Assignment := fun j => x j - shift j
def relaxed (t : Int) (z : Assignment) : Prop := {" ∧ ".join(inequalities + ["True"])}
def lpCost (t : Int) (z : Assignment) : Int := {objective}

theorem gapIdentity (t : Int) (z : Assignment) :
    lpCost t z - ({lower} : Int) * t = {gap} := by
  unfold lpCost
  omega

theorem lpBound (t : Int) (_ht : 0 < t) (z : Assignment) (hz : relaxed t z) :
    ({lower} : Int) * t ≤ lpCost t z := by
  unfold relaxed at hz
  {unpack}
  {proof}  exact weakDual cert{len(terms)} (gapIdentity t z)

theorem mapOK (x : Assignment) (hx : original x) :
    relaxed 1 (move x) ∧ lpCost 1 (move x) = normalized x := by
  simp [original] at hx
  simp [relaxed, lpCost, move, shift, normalized] <;> omega

theorem transferred : ∀ x, original x → ({lower} : Int) ≤ normalized x := by
  apply transfer (relaxed := relaxed 1) (c := lpCost 1) move
  · intro x hx
    exact ⟨(mapOK x hx).1, by rw [(mapOK x hx).2]; exact Int.le_refl _⟩
  · intro z hz
    simpa only [Int.mul_one] using lpBound 1 (by decide) z hz

theorem checkedNode (x : Assignment) (hx : original x) : {conclusion} := by
  have h := transferred x hx
  unfold normalized at h
  omega
"""
    if checked.primal is not None:
        t = lcm(*(v.denominator for v in checked.primal))
        value = _scaled(checked.upper, scale*t)
        source += "\n" + _coordinates("point", [_scaled(v, t) for v in checked.primal])
        source += f"""
theorem primalOK : relaxed {t} point ∧ lpCost {t} point = ({value} : Int) := by
  unfold relaxed lpCost
  decide
"""
        names.append("primalOK")
        if checked.lower == checked.upper:
            source += f"""
theorem tightLP : relaxed {t} point ∧ lpCost {t} point = ({lower} : Int) * {t} ∧
    ∀ t : Int, 0 < t → ∀ z, relaxed t z → ({lower} : Int) * t ≤ lpCost t z := by
  exact ⟨primalOK.1, by rw [primalOK.2]; decide, lpBound⟩
"""
            names.append("tightLP")
    source += "".join(f"run_cmd ORProof.audit `{name}\n" for name in names)
    return source, names, scale


def verify_ratio(instance, step, answer, factor):
    """Close a fixed minimization instance against every original feasible point."""
    if type(factor) is not int or factor < 1:
        raise Diagnostic("E_RANGE", "/factor", "positive integer", factor)
    transfer = verify_step(instance, step)
    model = transfer.model
    if model.sign != 1 or model.box != Ledger(instance).layout.root:
        raise Diagnostic("E_SCOPE", "/relax", "whole minimization instance", model.id)
    result = instance.evaluate(answer)
    if not result.feasible or transfer.raw < 0 or result.objective > factor * transfer.raw:
        raise Diagnostic("E_RATIO", "/answer", "feasible and within factor of nonnegative lower bound",
                         dict(feasible=result.feasible, cost=canonical(result.objective), lower=canonical(transfer.raw)))
    values = []
    for d in instance.problem.decisions:
        v = answer[d.name]
        values.extend(v if isinstance(v, (tuple, list)) else [v])
    source, names, scale = _source(instance, transfer)
    lower = _scaled(transfer.raw, scale)
    source += "\n" + _coordinates("answer", values)
    source += f"""
theorem checkedOriginal : original answer ∧
    ∀ x, original x → normalized answer ≤ {factor} * normalized x := by
  constructor
  · unfold original
    decide
  · intro x hx
    have h := transferred x hx
    have hb : normalized answer ≤ {factor} * ({lower} : Int) := by decide
    omega
run_cmd ORProof.audit `checkedOriginal
"""
    names.append("checkedOriginal")
    return _audit(transfer, source, names, scale, "instance", "kernel_ratio_checked")


def verify(instance, step):
    transfer = verify_step(instance, step)
    source, names, scale = _source(instance, transfer)
    return _audit(transfer, source, names, scale, "instance_region", "kernel_bound_checked")


def _audit(transfer, source, names, scale, scope, success):
    evidence = dict(transfer=transfer.record(), scale=scale, target_source=source, target_sha256=digest(source),
                    declarations=names, translation="trusted", scope=scope)
    try:
        version = build(ROOT)
        built = lake(ROOT, "build", "ORProof.Dual")
        if built.returncode:
            raise RuntimeError(built.stdout)
        status, axioms, log = audited_module(ROOT, source, names, backend=check_module)
    except (OSError, RuntimeError, subprocess.TimeoutExpired) as exc:
        return dict(evidence, status="unknown", reason="backend_unavailable", detail=str(exc))
    return dict(evidence, status=success if status == "accepted" else status,
                toolchain=version, axioms=axioms, log="" if status == "accepted" else log)
