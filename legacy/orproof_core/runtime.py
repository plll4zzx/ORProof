"""Interpret the guarded program or exhaust its reachable states for one input."""
from collections import Counter, deque
from dataclasses import asdict

from .contracts import fields
from .evidence import bundle, replay
from .ir import evaluate
from .model import need

WITNESS = "orproof.counterexample.v1"


def execute(model, program, mode="check", limit=10000, witness=None):
    need(model.scope == program.scope, "E_SCOPE: program compiled for different input")
    need(mode in ("run", "check", "replay"), "E_MODE: invalid execution mode")
    need(type(limit) is int and limit > 0, "E_BUDGET: positive state limit required")
    scope = asdict(model.scope)
    if mode == "replay":
        fields(witness, "schema scope program actions goal", "counterexample")
        need(
            witness["schema"] == WITNESS
            and witness["scope"] == scope
            and witness["program"] == program.digest,
            "E_SCOPE: different program, contract or instance",
        )
        actions = witness["actions"]
        need(
            type(actions) is list and all(type(a) is int for a in actions),
            "E_REPLAY: expected a list of integer choices",
        )

    visits = Counter()
    seen = set()
    frontier = deque([(program.entry, {}, ())])
    completed = 0
    result = {
        "schema": "orproof.execution.v1",
        "algorithm": program.name,
        "program": program.digest,
        "scope": scope,
        "mode": mode,
        "family_proof": "open",
        "implementation_refinement": "open",
    }

    def report(status, failure=None, **extras):
        if mode == "replay" and status != "unknown":
            need(
                failure is not None and extras.get("counterexample") == witness,
                "E_REPLAY: the supplied actions did not reproduce this goal",
            )
            status = "reproduced"
        answer = {
            **result,
            "status": status,
            "states": len(seen),
            "terminal_visits": completed,
            **extras,
        }
        if mode == "check":
            all_done = status == "instance_verified"
            def goal_status(name):
                if name == failure:
                    return status
                if not all_done:
                    return "open"
                return "checked" if visits[name] else "unreachable"

            answer["quantifier"] = "all_allowed_choices_on_this_instance"
            answer["obligations"] = [
                {
                    **g.describe(),
                    "visits": visits[g.name],
                    "status": goal_status(g.name),
                }
                for g in program.goals
            ]
        return answer

    while frontier:
        block, state, prefix = frontier.popleft()
        if block is program.loop:
            key = tuple(sorted(state.items()))
            if key in seen:
                continue
            if len(seen) >= limit:
                return report("unknown", reason="state_limit", limit=limit)
            seen.add(key)
        env = {**program.inputs, **state}

        def ev(expr):
            return evaluate(expr, env, model)

        for goal in block.checks:
            visits[goal.name] += 1
            try:
                if ev(goal.predicate):
                    continue
                reason = "condition is false"
                if goal.predicate.op == "defined":
                    ev(goal.predicate.args[0])
                elif goal.predicate.op == "feasible":
                    plan = ev(goal.predicate.args[0])
                    need(len(plan) == len(model.box), "wrong result length")
                    model.value(dict(zip(model.box, plan)))
            except ValueError as error:
                reason = str(error)
            else:
                if goal.name.startswith("requires."):
                    return report(
                        "inapplicable", goal.name, failed={**goal.describe(), "reason": reason}
                    )
            replay_data = {
                "schema": WITNESS,
                "program": program.digest,
                "scope": scope,
                "actions": list(prefix),
                "goal": goal.name,
            }
            return report(
                "refuted",
                goal.name,
                failed={
                    **goal.describe(),
                    "state": state,
                    "inputs": program.inputs,
                    "reason": reason,
                },
                counterexample=replay_data,
            )

        if block.kind == "next":
            after = {k: ev(expr) for k, expr in block.payload.items()}
            frontier.append((program.loop, after, prefix))
        elif block.kind == "return":
            completed += 1
            if mode != "check":
                plan = ev(block.payload)
                proof = bundle(
                    model,
                    [{"kind": fact} for fact in program.facts]
                    + [{"kind": "point", "point": dict(zip(model.box, plan))}],
                )
                verified = replay(model, proof)
                return report(
                    verified["status"],
                    actions=list(prefix),
                    evidence=proof,
                    **{k: v for k, v in verified.items() if k != "status"}
                )
        else:
            legal = [edge for edge in block.payload if ev(edge.guard)]
            if block.kind == "choose":
                if mode == "run":
                    legal = [min(legal, key=lambda e: ev(e.score))]
                elif mode == "replay":
                    need(len(prefix) < len(actions), "E_REPLAY: incomplete action sequence")
                    legal = [e for e in legal if e.action == actions[len(prefix)]]
                    need(legal, "E_REPLAY: illegal action")
            for edge in legal:
                trail = prefix if edge.action is None else prefix + (edge.action,)
                frontier.append((edge.target, state, trail))
    need(mode == "check" and completed, "E_EXECUTION: no completed path")
    return report("instance_verified")
