"""Finite, irrevocable staged choices. The selector never receives a scenario identity."""
from collections import Counter
from hashlib import sha256
from math import prod
import re

from core.information import _contract, _decode, feasible_sets
from core.math import Diagnostic, fields
from core.semantics import read, require
from core.wire import FRAME, limit


def _schedule(task, information, raw, horizon):
    doc = _decode(raw, "/commitments")
    fields(doc, "/commitments", ("schema", "information_sha256", "variables", "max_reads"))
    require(doc["schema"] == "orproof.commitments.v1", "/commitments/schema", "commitments v1", "invalid")
    require(doc["information_sha256"] == sha256(information).hexdigest(),
            "/commitments/information_sha256", "original signals", "different")
    slots = doc["variables"]
    require(type(slots) is list and len(slots) == len(task["variables"]),
            "/commitments/variables", "one time per variable", "size")
    for i, (slot, v) in enumerate(zip(slots, task["variables"])):
        path = f"/commitments/variables/{i}"
        fields(slot, path, ("name","stage"))
        require(slot["name"] == v["name"], path+"/name", v["name"], slot["name"])
        k = slot["stage"]
        require(type(k) is int and 0 <= k <= horizon, path+"/stage", [0,horizon], k)
    n = doc["max_reads"]
    require(type(n) is int and 0 <= n <= 4096, "/commitments/max_reads", [0,4096], n)
    return doc


def _solve(rows, stages, pools):
    """Eliminate unsupported prefixes backwards, then select in commitment order."""
    alive = list(pools)
    order = sorted(range(len(stages)), key=stages.__getitem__)
    rounds = scanned = 0
    if not all(alive):
        return None, rounds, scanned
    for k in sorted(set(stages), reverse=True):
        groups = {}
        for i, r in enumerate(rows):
            groups.setdefault(tuple(r["history"][:k]), []).append(i)
        columns = [j for j in order if stages[j] <= k]
        rounds += 1
        for group in groups.values():
            if len(group) == 1:
                continue
            projections = {i: {p: tuple(p[j] for j in columns) for p in alive[i]} for i in group}
            scanned += sum(map(len, projections.values()))
            common = set.intersection(*(set(m.values()) for m in projections.values()))
            if not common:
                return None, rounds, scanned
            for i in group:
                alive[i] = {p for p, v in projections[i].items() if v in common}
    # The same minimum committed prefix is available in every member of its class.
    return [min(pool, key=lambda p: tuple(p[j] for j in order)) for pool in alive], rounds, scanned


def _synthesize(rows, slots, points):
    """Drop signals whose removal preserves the chosen actions, then share tests."""
    ids, selectors = {}, []
    for j, slot in enumerate(slots):
        indices = list(range(slot["stage"]))

        def signatures(kept):
            table = {}
            for row, point in zip(rows, points):
                key = tuple(row["history"][i] for i in kept)
                if table.setdefault(key, point[j]) != point[j]:
                    return None
            return table

        for i in reversed(range(slot["stage"])):
            smaller = [t for t in indices if t != i]
            if signatures(smaller) is not None:
                indices = smaller
        table = signatures(indices)
        require(table is not None, "/commitments", "consistent choices", "conflict")
        counts = Counter(table.values())
        fallback = min(counts, key=lambda x: (-counts[x], x))
        branches = []
        for signals, value in sorted(table.items()):
            if value == fallback:
                continue
            guards = [ids.setdefault((i+1,s), len(ids)) for i,s in zip(indices,signals)]
            branches.append(dict(guards=guards,value=value))
        selectors.append(dict(name=slot["name"],branches=branches,fallback=fallback))
    return dict(schema="orproof.selector.v1",probes=[dict(signal=i,equals=s) for i,s in ids],
                selectors=selectors)


def _validate(task, schedule, program, horizon):
    fields(program, "/program", ("schema","probes","selectors"))
    require(program["schema"] == "orproof.selector.v1", "/program/schema", "selector v1", "invalid")
    probes, selectors = program["probes"], program["selectors"]
    require(type(probes) is list and type(selectors) is list and len(selectors)==len(schedule["variables"]),
            "/program", "probes and one selector per variable", "invalid")
    for i, p in enumerate(probes):
        path = f"/program/probes/{i}"
        fields(p, path, ("signal","equals"))
        require(type(p["signal"]) is int and 1 <= p["signal"] <= horizon and
                type(p["equals"]) is str and re.fullmatch(r"[A-Za-z0-9_]{1,48}",p["equals"]),
                path, "public signal test", "invalid")
    used, bound = set(), 0
    for j, (v, slot, s) in enumerate(zip(task["variables"],schedule["variables"],selectors)):
        path = f"/program/selectors/{j}"
        fields(s,path,("name","branches","fallback"))
        require(s["name"]==v["name"] and type(s["branches"]) is list, path, v["name"], "invalid")
        def check_value(x, loc):
            require(type(x) is int and v["lo"] <= x <= v["hi"], loc, "in-domain integer", x)
        check_value(s["fallback"],path+"/fallback")
        for k, b in enumerate(s["branches"]):
            loc = f"{path}/branches/{k}"
            fields(b,loc,("guards","value"))
            check_value(b["value"],loc+"/value")
            require(type(b["guards"]) is list and b["guards"],loc+"/guards","nonempty list","invalid")
            for g, i in enumerate(b["guards"]):
                ref = f"{loc}/guards/{g}"
                require(type(i) is int and 0 <= i < len(probes), ref, "valid probe index", i)
                signal = probes[i]["signal"]
                if signal > slot["stage"]:
                    raise Diagnostic("E_FUTURE", ref, slot["stage"], signal)
                used.add(i)
                bound += 1
    require(len(used)==len(probes), "/program/probes", "all probes referenced", "unused")
    limit("/commitments/max_reads", "static_reads", schedule["max_reads"], bound)
    return bound


def _emit(probes, selector, visible):
    reads = []
    for branch in selector["branches"]:
        matches = True
        for i in branch["guards"]:
            test = probes[i]
            signal = test["signal"]
            if not 1 <= signal <= len(visible):
                raise Diagnostic("E_FUTURE", "/program/visible", len(visible), signal)
            reads.append(signal)
            matches &= visible[signal-1] == test["equals"]
        if matches:
            return dict(value=branch["value"], reads=reads)
    return dict(value=selector["fallback"], reads=reads)


def _execute(program, stages, history):
    # Each call has only its prefix. Store results in original variable order.
    events = [None]*len(stages)
    for j in sorted(range(len(stages)), key=stages.__getitem__):
        events[j] = _emit(program["probes"],program["selectors"][j],tuple(history[:stages[j]]))
    return events


def plan(raw, information, commitments, program=None):
    task = read(raw)
    rows, _, horizon = _contract(task, raw, information)
    schedule = _schedule(task, information, commitments, horizon)
    slots = schedule["variables"]
    stages = [v["stage"] for v in slots]
    submitted = program is not None
    report = dict(schema="orproof.recourse.v1", commitments=sha256(commitments).hexdigest(),
                  origin="submitted" if submitted else "synthesized", stages=stages,
                  max_reads=schedule["max_reads"], scope="listed_scenarios", release="withheld")
    if submitted:
        candidate = _decode(program, "/program")
        bound = _validate(task,schedule,candidate,horizon)
    feasible = feasible_sets(task,rows)
    pools = [feasible[r["name"]] for r in rows]
    # Charge the extra offline pass separately. The selector cannot access these pools.
    points = prod(v["hi"]-v["lo"]+1 for v in task["variables"])
    report["offline"] = dict(domain_points=points, row_evaluations=points*sum(len(r["rules"]) for r in rows),
                             feasible_pairs=sum(map(len,pools)))
    if not submitted:
        points, rounds, scanned = _solve(rows,stages,pools)
        report["search"] = dict(rounds=rounds, projections=scanned)
        if points is None:
            limit("/commitments", "support_pairs", 500000, rounds * sum(map(len,pools))**2)
            return dict(report,status="infeasible",program=None)
        candidate = _synthesize(rows,slots,points)
        program = bytes(FRAME.encode(candidate, "/program"))
        bound = _validate(task,schedule,candidate,horizon)
    events = []
    for i, (row, pool) in enumerate(zip(rows,pools)):
        result = _execute(candidate,stages,row["history"])
        point = tuple(e["value"] for e in result)
        require(point in pool, f"/program/scenarios/{i}", "feasible execution", "violation")
        events.append(result)
    return dict(report,status="feasible",program=candidate,program_sha256=sha256(program).hexdigest(),
                events=events,static_reads=bound)
