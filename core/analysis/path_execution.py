"""Extract the trace observed by the certified scalar branching machine."""
from core.math import identity
from core.program.runtime import explore, run
from core.revision import require


def outcome(program, head, decision, record):
    proc = program.procedures[0]
    trace = record["trace"]
    require(record["status"] == "execution_checked" and len(trace) == record["counts"]["steps"] > head,
            "E_EVIDENCE", "/trace", "complete checked block steps", record["status"])
    slots = {slot: i for i, (slot, _, _) in enumerate(proc.layout)}
    events, actions = [], []
    for i, raw in enumerate(trace):
        pc = raw["block"]
        require(type(pc) is int and 0 <= pc < len(proc.blocks) and raw["op"] == proc.blocks[pc].op
                and raw["depth"] == 1 and raw["procedure"] == proc.name and (pc == i if i < head else pc >= head),
                "E_EVIDENCE", f"/trace/{i}", "bound scalar instruction", pc)
        if i < head:
            continue
        writes = []
        for slot, index, value in raw.get("assignments", []):
            require(index is None and slot in slots, "E_EVIDENCE", "/writes", "scalar location", slot)
            writes.append([slots[slot], value])
        if "action" in raw:
            actions.append(raw["action"])
        if raw["op"] == "choose":
            require(raw.get("fallback", False) == (not raw["allowed"]) and
                    ("action" in raw) == bool(raw["allowed"]), "E_EVIDENCE",
                    "/choose", "fallback iff no enabled actions", pc)
        # A successful assertion has no explicit 'taken' field in the interpreter.
        taken = True if raw["op"] == "assert" else raw.get("taken")
        events.append(dict(pc=pc, rank=raw.get("rank"), taken=taken,
                           allowed=raw.get("allowed", []), preferred=raw.get("preferred"),
                           action=raw.get("action"), writes=writes))
    require(actions == record["actions"] and events[0]["pc"] == head,
            "E_EVIDENCE", "/actions", "exact recorded choices and entry", actions)
    return dict(steps=record["counts"]["steps"], writes=record["counts"]["writes"],
                events=events, visits=sum(e["pc"] == head for e in events),
                answer=record["output"]["point"][decision])


def observe(program, task, cases, review, head, width, writes, limits):
    require(len(cases) == len(review) > 0, "E_COVERAGE", "/cases", "all regression inputs", len(review))
    decision = task.contract.problem.decisions[0].name
    rows = []
    for case, saved in zip(cases, review):
        search = explore(program, task, case, **limits)
        default = run(program, task, case, fuel=limits["fuel"], limit=limits["limit"])
        require(search["coverage"] == "complete" and search["status"] == "instance_checked"
                and not search["frontier"] and saved["instance"] == case.id
                and saved["digest"] == identity("exploration", search)
                and saved["default"]["digest"] == identity("trace", default),
                "E_COVERAGE", "/exploration", "all paths and preferred execution", search["status"])
        paths = [outcome(program, head, decision, r) for r in search["executions"]]
        preferred = outcome(program, head, decision, default)
        fuel = preferred["events"][0]["rank"] + 1
        require(type(fuel) is int and fuel > 0 and preferred in paths, "E_EVIDENCE",
                "/preferred", "positive visit bound and recorded preferred path", fuel)
        rows.append(dict(instance=case.id, paths=paths, preferred=[preferred],
                         fuel=fuel, max_steps=head+width*fuel, max_writes=head+writes*fuel))
    return rows
