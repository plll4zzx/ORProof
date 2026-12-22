"""Check explicit tour improvements and final neighborhood coverage in Lean."""
import subprocess

from core.math import Diagnostic
from .kernel import ROOT, audited_module, build, check_module, digest, lake


def _width(n):
    return n * (n - 3) // 2 if n >= 4 else 0


def render(distances, routes, actions, costs, symmetric, complete, *, budget=None, evaluated=None, last_scan=None):
    if budget is None and (evaluated is not None or last_scan is not None):
        raise Diagnostic("E_ENCODING", "/budget", "budget for execution proof", "missing")
    if (not routes or not routes[0] or len(costs) != len(routes) or len(actions)+1 != len(routes)
            or len(distances) != len(routes[0])**2
            or any(len(pair) != 2 for pair in actions)
            or any(type(x) is not int or x < 0 for row in (distances, costs, *routes, *actions) for x in row)):
        raise Diagnostic("E_ENCODING", "/reversal", "natural distances, routes, moves and costs", "invalid")
    n = len(routes[0])
    source = f"""import ORProof.{'Descent' if budget is not None else 'Reversal'}
import ORProof.Audit
open ORProof.Reversal
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def distances (a b : Nat) : Int :=
  if a < {n} ∧ b < {n} then ({list(distances)} : List Int)[a * {n} + b]?.getD 0 else 0
"""
    names = ["ORProof.Reversal.preservesTour", "ORProof.Reversal.decreases", "ORProof.Reversal.inheritBound"]
    if symmetric:
        source += f"""
theorem sym : ∀ a b, distances a b = distances b a := by
  have finite : ∀ a b : Fin {n}, distances a.val b.val = distances b.val a.val := by decide
  intro a b
  by_cases ha : a < {n}
  · by_cases hb : b < {n}
    · exact finite ⟨a, ha⟩ ⟨b, hb⟩
    · simp [distances, hb]
  · simp [distances, ha]

theorem boundaryOK (a u v b : Nat) (xs : List Nat) :
    walk distances a (v :: (xs.reverse ++ [u])) b - walk distances a (u :: (xs ++ [v])) b =
      distances a v + distances u b - distances a u - distances v b :=
  boundary distances sym a u v b xs
"""
        names.extend(["sym", "boundaryOK"])
    for i, route in enumerate(routes):
        source += f"\ndef route{i} : List Nat := {list(route)}\n"
        facts = [f"tour {n} route{i}", f"cost distances route{i} = {costs[i]}"]
        if i:
            a, b = actions[i-1]
            facts += [f"allowed {n} {a} {b}", f"route{i} = flip route{i-1} {a} {b}",
                      f"cost distances route{i} < cost distances route{i-1}"]
        source += f"theorem step{i} : {' ∧ '.join(facts)} := by\n  unfold tour\n"
        if i:
            source += "  unfold allowed\n"
        source += "  decide\n"
        names.append(f"step{i}")
    last = len(routes)-1
    source += f"\ntheorem nonworse : cost distances route{last} ≤ cost distances route0 := by decide\n"
    names.append("nonworse")
    source += f"""
theorem retained (scale limit : Int) (hs : 0 ≤ scale)
    (h : scale * cost distances route0 ≤ limit) : scale * cost distances route{last} ≤ limit :=
  inheritBound hs nonworse h
"""
    names.append("retained")
    if complete:
        source += f"""
theorem localOK : localMin distances {n} route{last} := by
  unfold localMin allowed
  decide
"""
        names.append("localOK")
    if budget is not None:
        if (type(budget) is not int or budget < 0 or type(evaluated) is not int or evaluated < 0
                or type(complete) is not bool or type(last_scan) is not list
                or any(type(a) is not list or len(a) != 2 or any(type(i) is not int or i < 0 for i in a)
                       for a in last_scan)):
            raise Diagnostic("E_ENCODING", "/budget", "natural budget, work and ordered final scan", "invalid")

        def pairs(items):
            return "[" + ", ".join(f"({i}, {j})" for i, j in items) + "]"

        source += f"""
theorem distanceFloor : ∀ a b, 0 ≤ distances a b := by
  have finite : ∀ a b : Fin {n}, 0 ≤ distances a.val b.val := by decide +kernel
  intro a b
  by_cases ha : a < {n}
  · by_cases hb : b < {n}
    · exact finite ⟨a, ha⟩ ⟨b, hb⟩
    · simp [distances, hb]
  · simp [distances, ha]

def policy := plan distances {n} distanceFloor
theorem scanWidth : (moves {n}).length = {_width(n)} := by decide +kernel
theorem sufficientWork : ((cost distances route0).toNat + 1) * (moves {n}).length =
    {(costs[0] + 1) * _width(n)} := by decide +kernel
def observed : ORProof.Descent.Result (List Nat) (Nat × Nat) :=
  ⟨route{last}, {pairs(actions)}, {str(complete).lower()}⟩
theorem selectedRun : policy.run (policy.rounds {budget}) route0 = observed := by decide +kernel
theorem finalScan : policy.lastScan {budget} observed = {pairs(last_scan)} := by decide +kernel
theorem scanCharge : policy.charged {budget} observed = {evaluated} := by decide +kernel
theorem exitContract :
    tour {n} observed.point ∧
    cost distances observed.point + (observed.moves.length : Int) ≤ cost distances route0 ∧
    {evaluated} ≤ {budget} ∧
    (observed.closed = true → localMin distances {n} observed.point) ∧
    (observed.closed = false → observed.moves.length = policy.rounds {budget}) ∧
    (((cost distances route0).toNat + 1) * (moves {n}).length ≤ {budget} → observed.closed = true) := by
  rw [← scanCharge, ← selectedRun]
  exact contract distances {n} distanceFloor {budget} route0 step0.1
"""
        names.extend(["ORProof.Descent.Plan.best", "ORProof.Descent.Plan.correct",
                      "ORProof.Descent.Plan.terminates", "ORProof.Descent.Plan.exhausted",
                      "ORProof.Reversal.moves_iff", "ORProof.Reversal.contract", "distanceFloor",
                      "scanWidth", "sufficientWork", "selectedRun", "finalScan", "scanCharge", "exitContract"])
    source += "".join(f"run_cmd ORProof.audit `{name}\n" for name in names)
    return source, names


def verify(distances, routes, actions, costs, symmetric, complete, *, budget=None, evaluated=None, last_scan=None):
    """Called with reconstructed natural-number data only."""
    source, names = render(distances, routes, actions, costs, symmetric, complete,
                           budget=budget, evaluated=evaluated, last_scan=last_scan)
    evidence = dict(declarations=names, target_source=source, target_sha256=digest(source), translation="trusted")
    try:
        version = build(ROOT)
        built = lake(ROOT, "build", "ORProof.Descent")
        if built.returncode:
            raise RuntimeError(built.stdout)
        status, axioms, log = audited_module(ROOT, source, names, backend=check_module)
    except (OSError, RuntimeError, subprocess.TimeoutExpired) as exc:
        return dict(evidence, status="unknown", reason="backend_unavailable", detail=str(exc))
    if budget is not None and status == "accepted":
        width = _width(len(routes[0]))
        evidence["policy"] = dict(
            scope="lean_ordered_descent", theorem="ORProof.Reversal.contract",
            unit="candidate_moves", width=width, budget=budget, evaluated=evaluated,
            sufficient=(costs[0] + 1) * width, closed=complete, implementation_refinement="open",
            sources={name: digest((ROOT / name).read_text(encoding="utf8")) for name in
                     ("ORProof/Reversal.lean", "ORProof/Descent.lean", "reversal.py", "../library/two_opt.py")},
        )
    return dict(evidence, status="kernel_checked" if status == "accepted" else status,
                toolchain=version, axioms=axioms, log="" if status == "accepted" else log)
