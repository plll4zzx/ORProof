"""Compare two named, fixed-decision snapshots without granting release authority."""
from hashlib import sha256

from core.semantics import inspect, lower, points, read, require, source_value


def _rules(data):
    return {(s["name"], r["rule"]): r for s in data["scenarios"] for r in s["rows"]}


def analyze(prior, raw):
    old, new = read(prior), read(raw)
    for key in ("unit", "variables", "guarantee"):
        require(old[key] == new[key], "/transition/"+key, "same declaration", "changed")
    require(old["guarantee"] == "optimal", "/transition", "optimal tasks", old["guarantee"])
    previous = lower(prior)
    best = inspect(prior, previous)["best"]
    left, right = _rules(old), _rules(new)
    changes = []
    for key in sorted(set(left) | set(right)):
        if left.get(key) != right.get(key):
            status = "added" if key not in left else "removed" if key not in right else "changed"
            changes.append(dict(scenario=key[0], rule=key[1], status=status,
                                before=left.get(key), after=right.get(key)))
    lost = gained = None
    for point in points(new):
        before = not source_value(old, point)[0]
        after = not source_value(new, point)[0]
        if before and not after and lost is None:
            lost = list(point)
        if after and not before and gained is None:
            gained = list(point)
        if lost is not None and gained is not None:
            break
    relation = ("equal" if lost is None and gained is None else "tightened" if gained is None else
                "relaxed" if lost is None else "incomparable")
    changed = [key for key in ("direction", "objective", "constant") if old[key] != new[key]]
    retained = recheck = None
    if best is not None:
        failed, value = source_value(new, best["point"])
        recheck = dict(point=best["point"], old_value=best["value"], new_value=value,
                       feasible=not failed, violations=failed)
        if gained is None and not changed:
            retained = dict(kind="lower" if old["direction"] == "minimize" else "upper", value=best["value"])
    elif gained is None:
        retained = dict(kind="infeasible")
    report = dict(previous=sha256(prior).hexdigest(), current=sha256(raw).hexdigest(),
                  previous_ir=previous.id, changed_rules=changes, changed_objective=changed,
                  relation=relation, lost=lost, gained=gained, recheck=recheck,
                  retained=retained, release="withheld")
    return (prior, previous, best), report
