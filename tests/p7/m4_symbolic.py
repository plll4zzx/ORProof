"""Propose scenario edits and emit instance goals against the unchanged Gap semantics."""
import json
import time

from core import backends, semantics
from core.math import fields, loads, scalar
from formal.semantics import _literal
from tests.p7.research_matrix import check


def encode(model):
    return json.dumps(model, sort_keys=True, separators=(",", ":")).encode("ascii")


def parse(raw):
    check(len(raw) <= 65536, "input_size")
    task = loads(raw.decode("ascii"))
    fields(task, "", ("model", "ratio"))
    model = task["model"]
    semantics.lower_witness(encode(model))
    factor = scalar("Rat", task["ratio"], "/ratio")
    check(model["direction"] == "minimize" and factor >= 1, "unsupported guarantee")
    check(len(model["variables"]) <= 6, "overlap_screen_limit")
    return model, factor


def propose(model, mode, budget_ms):
    """Minimize over a relaxation. Feedback is always in original coordinates."""
    check(mode in ("box", "full", "refine"), "unknown mode")
    deadline = time.monotonic_ns() + budget_ms * 1000000
    scenarios = model["scenarios"]
    active = list(scenarios) if mode == "full" else []
    history = []
    point = [v["lo"] if c >= 0 else v["hi"]
             for c, v in zip(model["objective"], model["variables"], strict=True)]
    while True:
        step = dict(active=[s["name"] for s in active])
        history.append(step)
        if active:
            ir = semantics.lower_witness(encode(dict(model, scenarios=active)))
            remaining = (deadline-time.monotonic_ns()) // 1000000
            if remaining <= 0:
                return history, "timeout"
            reply = backends.solve(ir.instance, unit=ir.unit, dual=False, timeout_ms=remaining)
            answer = backends.audit(ir.instance, reply, unit=ir.unit)
            step.update(backend=reply["backend"], result=reply["status"])
            if answer["point"] is None:
                return history, "no_candidate"
            point = [answer["point"][name] for name in ir.order]
        failed, cost = semantics.source_value(model, point)
        step.update(point=point, cost=cost, violations=failed)
        if not failed:
            return history, "candidate"
        if mode != "refine":
            return history, "infeasible_candidate"
        names = {r["scenario"] for r in failed}
        add = [s for s in scenarios if s["name"] in names and s not in active]
        if not add:
            return history, "stalled"
        pressure = {s["name"]: sum(r["scenario"] == s["name"] for r in failed) for s in add}
        active.insert(0, max(add, key=lambda s: pressure[s["name"]]))


def render(model, factor, history, tactic="omega"):
    """Only data literals and list arity depend on the task. Never enumerate the box."""
    check(tactic in ("omega", "grind"), "unknown proof method")
    point = history[-1]["point"]
    check(all(type(step["point"]) is list and len(step["point"]) == len(model["variables"])
              and all(type(i) is int for i in step["point"]) and type(step["cost"]) is int
              for step in history), "noninteger witness")
    broken = [model["variables"][0]["hi"] + 1, *point[1:]]
    names = ["solution", "returnedCost", "outside"]
    proof = ["import ORProof.Gap", "open ORProof Semantics", "set_option maxHeartbeats 4000000",
             "set_option maxRecDepth 6000", "def input : Task := readTask "+_literal(encode(model).decode())]
    indices = {s["name"]: i for i, s in enumerate(model["scenarios"])}
    for i, step in enumerate(history[:-1]):
        # A failed point alone does not justify adding an arbitrary scenario.
        after = history[i+1]["active"]
        check(after and after[1:] == step["active"], "invalid revision")
        added = f"input.scenarios[{indices[after[0]]}]"
        active = "[" + ", ".join(f"input.scenarios[{indices[k]}]" for k in step["active"]) + "]"
        names.extend([f"cut{i}", f"progress{i}"])
        proof.extend([f"def active{i} : Separation.Active := {active}",
                      f"def added{i} : Scenario := {added}",
                      f"theorem cut{i} : Separation.Cut input active{i} "
                      f"(some ({step['point']}, ({step['cost']} : Int))) added{i} := by",
                      "  unfold Separation.Cut; decide +kernel",
                      f"theorem progress{i} : Separation.missing (added{i} :: active{i}) input.scenarios <",
                      f"    Separation.missing active{i} input.scenarios :=",
                      f"  Separation.decrease _ _ _ cut{i}.2.1 cut{i}.1"])
    proof.extend([f"theorem solution : Gap.Ratio input {point} {factor.numerator} {factor.denominator} := by",
                  "  refine ⟨rfl, by decide, by decide, ⟨by change valid input = true; decide +kernel, by simp [input, inside], by decide +kernel⟩, ?_⟩",
                  "  intro p hp", "  obtain ⟨h, ok⟩ := hp"])
    for i in range(len(model["variables"])):
        proof.extend([f"  obtain _ | ⟨x{i}, p⟩ := p", "  · simp [input, inside] at h"])
    proof.extend(["  cases p", "  · simp [safe, accepts, input, inside, cost, dot] at h ok ⊢",
                  f"    <;> {tactic}", "  · simp [input, inside] at h"])
    proof.extend([f"theorem returnedCost : cost input {point} = ({history[-1]['cost']} : Int) := by decide +kernel",
                  f"theorem outside : ¬ Gap.Ratio input {broken} {factor.numerator} {factor.denominator} := by",
                  "  intro bad", "  have h := bad.2.2.2.1.2.1", "  simp [inside, input] at h"])
    proof.extend(f"run_cmd ORProof.audit `{name}" for name in names)
    return "\n".join(proof)+"\n", names
