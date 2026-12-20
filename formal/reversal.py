"""Check explicit tour improvements and final neighborhood coverage in Lean."""
import subprocess

from core.math import Diagnostic
from .kernel import ROOT, audited_module, build, check_module, digest, lake


def render(distances, routes, actions, costs, symmetric, complete):
    if (not routes or not routes[0] or len(costs) != len(routes) or len(actions)+1 != len(routes)
            or len(distances) != len(routes[0])**2
            or any(len(pair) != 2 for pair in actions)
            or any(type(x) is not int or x < 0 for row in (distances, costs, *routes, *actions) for x in row)):
        raise Diagnostic("E_ENCODING", "/reversal", "natural distances, routes, moves and costs", "invalid")
    n = len(routes[0])
    source = f"""import ORProof.Reversal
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
    source += "".join(f"run_cmd ORProof.audit `{name}\n" for name in names)
    return source, names


def verify(distances, routes, actions, costs, symmetric, complete):
    """Called with reconstructed natural-number data only."""
    source, names = render(distances, routes, actions, costs, symmetric, complete)
    evidence = dict(declarations=names, target_source=source, target_sha256=digest(source), translation="trusted")
    try:
        version = build(ROOT)
        built = lake(ROOT, "build", "ORProof.Reversal")
        if built.returncode:
            raise RuntimeError(built.stdout)
        status, axioms, log = audited_module(ROOT, source, names, backend=check_module)
    except (OSError, RuntimeError, subprocess.TimeoutExpired) as exc:
        return dict(evidence, status="unknown", reason="backend_unavailable", detail=str(exc))
    return dict(evidence, status="kernel_checked" if status == "accepted" else status,
                toolchain=version, axioms=axioms, log="" if status == "accepted" else log)
