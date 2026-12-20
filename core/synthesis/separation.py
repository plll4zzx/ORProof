"""Counterexample-guided scenario generation for one fixed host decision."""
from hashlib import sha256

from core.math import Diagnostic, identity
from core.semantics import inspect, lower, points, read, require, source_value


def _authorize(ok, path, expected, actual):
    if not ok:
        raise Diagnostic("E_AUTHORITY", path, expected, actual)


def _groups(ir):
    """Only references to frozen terms may enter an active subproblem."""
    rows = iter(ir.instance.problem.constraints)
    return {s: tuple(next(rows) for _ in rules) for s, rules in ir.links}


def _filter(pool, rows, order):
    # Evaluate all new rows even if one fails, so the work count is exact.
    for point, value in pool:
        env = dict(zip(order, point))
        if all(tuple(row.evaluate(env) for row in rows)):
            yield point, value


def _best(pool, minimize):
    if not pool:
        return None
    # min and max both select the first extremum in the enumeration order.
    point, value = (min if minimize else max)(pool, key=lambda item: item[1])
    return dict(point=list(point), value=value)


def search(raw, *, seed=None, budget=None, cap=None, actions=None):
    """Solve only active constraints, adding a violated scenario per revision.

    A policy may supply a prefix of exact actions from an earlier frontier.
    Any remaining budget uses the first violated scenario in host order.
    Work on the cold reference starts only after the search has stopped.
    """
    data, ir = read(raw), lower(raw)
    groups = _groups(ir)
    active = [next(iter(groups))] if seed is None else seed
    _authorize(type(active) is list and active and
               all(type(k) is str and k in groups for k in active) and len(set(active))==len(active),
               "/seed", "nonempty distinct host scenarios", active)
    if budget is None:
        budget = len(groups)-len(active)
    _authorize(type(budget) is int and 0 <= budget <= 64, "/budget", "0..64 additions", budget)
    actions = [] if actions is None else actions
    _authorize(type(actions) is list and len(actions) <= budget, "/actions", "prefix within budget", actions)
    minimize = data["direction"]=="minimize"
    optimize = data["guarantee"]=="optimal"
    _authorize(cap is None or (type(cap) is int and abs(cap)<=10**12 and minimize and optimize),
               "/cap", "integer cost limit for minimization with optimality", cap)

    host = dict(input=sha256(raw).hexdigest(), ir=ir.id, contract=ir.contract.id,
                scenarios=list(groups), guarantee=data["guarantee"], direction=data["direction"],
                unit=ir.unit, cap=cap)
    task = identity("separation.task", host)
    objective = ir.instance.problem.objective
    pool = [(p, objective.evaluate(dict(zip(ir.order,p)))) for p in points(data)]
    total = len(pool)
    full_rows = sum(map(len,groups.values()))
    work = dict(objectives=total, new_rows=0, separation_rows=0, checks=0, revisions=0)
    delta = active
    history = []
    while True:
        rows = tuple(row for key in delta for row in groups[key])
        before = len(pool)
        pool = list(_filter(pool, rows, ir.order))
        best = _best(pool, minimize)
        work["new_rows"] += len(rows)*before
        revision = identity("separation.state", [task, active])
        current = dict(revision=revision, active=active, added=delta, examined=before,
                       remaining=len(pool), best=best, violations=[], allowed=[], applied=None)
        history.append(current)
        if best is None:
            status = "infeasible"
            break
        if optimize:
            current["bound"] = dict(kind="lower" if minimize else "upper", value=best["value"])
        failed, value = source_value(data, best["point"])
        work["checks"] += 1
        work["objectives"] += 1
        work["separation_rows"] += full_rows
        require(value==best["value"] and not any(f["scenario"] in active for f in failed),
                "/separation", "source and active terms agree", failed)
        current["violations"] = failed
        if cap is not None and best["value"] > cap:
            status = "conflict"
            break
        if not failed:
            status = "optimal" if optimize else "feasible"
            break
        violated = dict.fromkeys(f["scenario"] for f in failed)
        allowed = [dict(kind="add_scenario", parent=revision, scenario=s) for s in violated]
        current["allowed"] = allowed
        n = work["revisions"]
        if n==budget:
            status = "open"
            break
        proposal = actions[n] if n < len(actions) else allowed[0]
        _authorize(proposal in allowed, f"/actions/{n}", allowed, proposal)
        current["applied"] = dict(proposal)
        current["origin"] = "agent" if n < len(actions) else "first_violation"
        work["revisions"] += 1
        delta = [proposal["scenario"]]
        active = delta + active

    _authorize(len(actions)<=work["revisions"], "/actions", "no edits after exit", actions)
    work["solves"] = len(history)
    work["row_checks"] = work["new_rows"] + work["separation_rows"]
    # No cold answer leaks into budget-limited proposals.
    reference = None
    if status!="open":
        cold = inspect(raw,ir)
        reference = dict(best=cold["best"], feasible=cold["feasible"], points=total,
                         objectives=total, row_checks=total*full_rows)
        if status=="conflict":
            require(cold["best"] is None or cold["best"]["value"]>cap,
                    "/reference", "no decision within limit", cold["best"])
        else:
            require(cold["best"]==best, "/reference", "cold and incremental answers agree", best)

    return dict(schema="orproof.separation.v1", host=host, task=task, seed=history[0]["active"],
                budget=budget, steps=history, work=work, reference=reference, status=status,
                answer=best if status in ("optimal","feasible") else None,
                pending=["add_violated_scenario", "full_host_guarantee"] if status=="open" else [],
                release="withheld")
