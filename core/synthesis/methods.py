"""Generate affine subgoals. Only the caller's original Branch can check evidence."""
from fractions import Fraction

from core.math import Diagnostic, canonical, identity, scalar

FRESH = object()


def _solve(columns):
    """Solve for a fixed support. Rank deficiency is an open goal."""
    matrix = [list(row) for row in zip(*columns)]
    n = len(columns) - 1
    for i in range(n):
        pivot = next((j for j in range(i, len(matrix)) if matrix[j][i]), None)
        if pivot is None:
            return None
        matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
        matrix[i] = [x / matrix[i][i] for x in matrix[i]]
        for j, row in enumerate(matrix):
            if j != i and row[i]:
                matrix[j] = [x - row[i]*y for x, y in zip(row, matrix[i])]
    weights = [row[-1] for row in matrix[:n]]
    if any(row[-1] for row in matrix[n:]) or any(w < 0 for w in weights):
        return None
    return weights


def combine(catalog, task, revision, model, branch, support, *, unavailable=(), replay=FRESH):
    """Bind the method to host rows. Hints select names only, never coefficients or facts."""
    names = tuple(support)
    rows = tuple(row for row in branch.rows if row.name in names)
    if len(rows) != len(names):
        raise Diagnostic("E_REFERENCE", "/support", "distinct original rows", names)
    if len(rows) > 64 or len(branch.variables) > 64:
        raise Diagnostic("E_BUDGET", "/method", "at most 64 rows and variables", branch.name)
    goal = identity("combination-goal", [model, branch.record(), names])
    facts = [["affine", goal]]
    missing = [r.name for r in rows if not r.origin or r.name in unavailable]
    if not missing:
        facts.append(["sourced", goal])
    matches = [m for m in catalog.search(facts, ["nonnegative", goal])
               if m["entry"] == "combine_rows@1"]
    if len(matches) != 1 or (matches[0]["kind"], matches[0]["generator"]) != (
            "method", "match_coefficients"):
        raise Diagnostic("E_METHOD", "/catalog", "registered combination method", goal)
    match = matches[0]
    run = dict(task=task, revision=revision, model=model, goal=goal, binding=match,
               support=list(names), missing=missing, rule="linear-bound.v1",
               outcome="blocked", pending=match["outstanding"], proposal=None,
               costs=dict(rows=len(rows), equations=len(branch.variables)+1))
    if missing or match["status"] != "proposal_only":
        return run

    def column(row):
        terms = dict(row.terms)
        return [terms.get(k, Fraction(0)) for k in branch.variables] + [row.constant]

    columns = [column(row) for row in (*rows, branch.goal)]
    run.update(equations=[canonical(c) for c in columns], pending=["check_combination"])
    if replay is FRESH:
        weights = _solve(columns)
        if weights is None:
            return dict(run, outcome="open", pending=["change_support"])
        proposal = branch.propose(model, dict(zip((row.name for row in rows), weights)))
    else:
        proposal = replay
        branch.check(model, proposal)
        for name, value in proposal["multipliers"].items():
            if name not in names and scalar("Rat", value, "/multipliers"):
                raise Diagnostic("E_SCOPE", "/support", "zero outside support", name)
    return dict(run, outcome="proposed", proposal=proposal)
