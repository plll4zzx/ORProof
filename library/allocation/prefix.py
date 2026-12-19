"""Two-shift purchase lower bounds, mapped back to the actual allocation rows."""
from core.analysis.linear import Branch, Row
from core.math import Diagnostic, canonical, identity, scalar
from core.search.relaxation import derive, verify_step
from .model import original


def _prefix(s):
    """Use the demand due by the first shift, then all demand. No release authority."""
    root = original(s)
    if (s.shifts != (1, 2, 1, 2) or s.purchase_limits[:2] != (0, 0)
            or not all(s.purchase_limits[2:]) or s.price[0] != s.price[1]):
        raise Diagnostic("E_ENCODING", "/allocation", "two regular and two extra buckets", s.buckets)
    regular, _, early, late = s.price
    early_need = sum(v for v, deadline in zip(s.demand, s.deadlines) if deadline <= 1) - s.capacity[0]
    total_need = s.total-sum(s.capacity[:2])
    w1, w2 = early-late, late-regular
    if min(w1, w2) < 0:
        raise Diagnostic("E_SIGN", "/allocation/price", "nonincreasing premiums", s.price)
    fixed = regular*s.total
    bound = fixed + w1*early_need + w2*total_need
    model = derive(root.instance)
    inputs = dict(snapshot=s.id, mapping=model.id, rules=[c.rule.key for c in root.clauses],
                  paths=[list(c.original_terms) for c in root.clauses])
    scope = identity("allocation-prefix.v1", inputs)
    rows = (Row.make("due", dict(e1=1), -early_need, dict(snapshot=s.id, clauses=inputs["rules"][:3])),
            Row.make("total", dict(e1=1, e2=1), -total_need, dict(snapshot=s.id, clauses=inputs["rules"][:2])))
    goal = Row.make("cost", dict(e1=early-regular, e2=late-regular), fixed-bound,
                    dict(snapshot=s.id, clause=inputs["rules"][-1], fixed=fixed, lower=bound))
    branch = Branch("purchase", ("e1", "e2"), rows, goal)
    return branch, scope, inputs, root, model


def prefix_problem(s):
    """Expose only the affine subgoal and its binding, without a proposed proof."""
    branch, scope, *_ = _prefix(s)
    return branch, scope


def prefix_bound(s, certificate=None):
    branch, scope, inputs, root, model = _prefix(s)
    regular, _, early, late = s.price
    fixed, bound = branch.goal.origin["fixed"], branch.goal.origin["lower"]
    if certificate is None:
        certificate = branch.propose(scope, dict(due=early-late, total=late-regular))
    checked = branch.check(scope, certificate)
    # Expand the same multipliers back onto demand equalities, regular capacities
    # and the forbidden second-shift cells of orders due in shift one.
    due, total = (scalar("Rat", certificate["multipliers"][k], "/multipliers/"+k) for k in ("due", "total"))
    paths = inputs["paths"]
    weights = {}
    for i, deadline in enumerate(s.deadlines):
        weights[paths[0][i], "reverse_equality"] = regular+total+(due if deadline <= 1 else 0)
        if deadline <= 1:
            for j in (1, 3):
                weights[paths[2][4*i+j], "<="] = due
    weights[paths[1][0], "<="] = total+due
    weights[paths[1][1], "<="] = total
    dual = [weights.get((r["path"], r["rule"]), 0) for r in model.mapping["rows"]]
    step = model.step(dict(dual=canonical(dual)))
    transfer = verify_step(root.instance, step)
    if transfer.bound != bound:
        raise Diagnostic("E_MAPPING", "/allocation/dual", bound, canonical(transfer.bound))
    return dict(snapshot=s.id, sources=inputs, certificate=certificate, combination=checked,
                fixed=fixed, lower=bound, step=step, secondary="open", release="withheld")
