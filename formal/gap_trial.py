"""Isolated, fresh graph and Lean run for one comparison cell."""
from core.backends import isolated
from core.synthesis.ablation import generate, outcomes
from formal.gap import _certify


def execute(request, now, checkpoint):
    times = dict(start_ns=now(), first_feasible_ns=None, curve=[])
    spec = request["spec"]

    def observe(name, evidence):
        if not isinstance(evidence, dict) or "execution" not in evidence:
            return
        curve = times["curve"]
        if not curve or evidence["value"] < curve[-1]["cost"]:
            at = now()
            if not curve:
                times["first_feasible_ns"] = at
            curve.append(dict(at_ns=at, cost=evidence["value"], rule=name))

    last = None

    def phase(name):
        nonlocal last
        current = now()
        if name == "start":
            times.setdefault("reformulation_ns", []).append({})
        else:
            times["reformulation_ns"][-1][name] = current-last
        last = current

    plan, trace = generate(spec, request["mode"], request["control"], request["catalog"],
                           request["rules"], observe, compare_maps=request.get("compare_maps", False),
                           phase=phase)
    times["generation_ns"] = now()-times["start_ns"]
    # Preserve pre-kernel work for interrupted runs, with zero proof authority.
    checkpoint(dict(phase="generated", times=times, work=trace["work"], plan=plan))
    before = now()

    def emitted():
        times["emit_ns"] = now()-before

    checked = _certify(spec, trace, emitted=emitted)
    end = now()
    times["verification_ns"] = end-before-times["emit_ns"]
    times["certified_ns"] = end if checked["status"] == "proved" else None
    checkpoint(dict(phase="checked", times=times, plan=plan, trace=checked,
                    result=outcomes(plan, checked)))


if __name__ == "__main__":
    raise SystemExit(isolated.child(execute))
