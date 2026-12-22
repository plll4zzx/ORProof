"""Construct exact finite-horizon Bellman certificates and replay their local equations."""
from fractions import Fraction
from itertools import chain
from math import lcm

from core.analysis.scopes import SCHEMA, stage_domain
from core.math import fields, identity
from core.revision import require
from core.wire import INTEGER_DIGITS


def compile_scope(scope):
    fields(scope, "", ("schema", "model"))
    m = scope["model"]
    require(scope["schema"] == SCHEMA and type(m) is dict and m.get("kind") == "recurrence",
            "E_CAPABILITY", "/model", "layered recurrence", "other scope")
    domain = stage_domain(m)
    scale = 1
    limit = 10**INTEGER_DIGITS
    gains = (g for layer in domain.stages for edges in layer.values() for g, _ in edges.values())
    for v in chain(domain.terminal.values(), gains):
        scale = lcm(scale, v.denominator)
        require(scale < limit, "E_BUDGET", "/scale", "representable unit", "too large")
    return domain, scale


def certificate(domain, scale, tables, policies):
    path, reward = domain.walk(lambda i, s: policies[i][s])
    require(tables[0][domain.initial] == reward, "E_RECOVERY", "/path", "attain initial value", "mismatch")

    def units(v):
        n = v * scale
        require(n.denominator == 1, "E_EVIDENCE", "/scale", "exact integer", "inexact")
        return n.numerator

    rows = [[[s, [units(values[s]), actions[s]]] for s in domain.states]
            for values, actions in zip(tables, policies + [dict.fromkeys(domain.states, "")])]
    steps = [dict(src=u, action=a, dst=v, gain=units(g)) for u, a, v, g in path]
    return dict(rows=rows, path=steps, scale=scale, value=[reward.numerator, reward.denominator])


def solve(scope, candidate=None):
    domain, scale = compile_scope(scope)
    tables, policies = domain.backward()
    if candidate is not None:
        # A tied optimal submission must keep its own actions throughout recovery.
        path = domain.submission(candidate, tables[0][domain.initial])
        for i, (u, action, _, _) in enumerate(path):
            policies[i][u] = action
    return [certificate(domain, scale, tables, policies)]


def reconstruct(scope, candidate, answers):
    """Check each row against its successor, without running backward optimization."""
    domain, scale = compile_scope(scope)
    require(type(answers) is list and len(answers) == 1, "E_EVIDENCE", "/answers", "one table", "invalid")
    answer = answers[0]
    fields(answer, "/answers/0", ("rows", "path", "scale", "value"))
    rows = answer["rows"]
    require(type(rows) is list and len(rows) == len(domain.stages)+1, "E_COVERAGE", "/rows",
            "one row per stage and terminal", "invalid")
    tables, policies = [], []
    for i, row in enumerate(rows):
        loc = f"/rows/{i}"
        require(type(row) is list and len(row) == len(domain.states), "E_COVERAGE", loc, "all states", "invalid")
        values, actions = {}, {}
        for s, item in zip(domain.states, row):
            require(type(item) is list and len(item) == 2 and item[0] == s and type(item[1]) is list
                    and len(item[1]) == 2 and type(item[1][0]) is int and type(item[1][1]) is str,
                    "E_EVIDENCE", loc, "ordered state, units and action", "invalid")
            values[s], actions[s] = Fraction(item[1][0], scale), item[1][1]
        tables.append(values)
        if i < len(domain.stages):
            policies.append(actions)
    require(tables[-1] == domain.terminal, "E_EVIDENCE", "/terminal", "original terminal values", "mismatch")
    for i, layer in enumerate(domain.stages):
        for s, edges in layer.items():
            chosen = policies[i][s]
            loc = f"/rows/{i}/{s}"
            require(chosen in edges, "E_RECOVERY", loc, "available action", chosen)
            v = tables[i][s]
            for a, (gain, dest) in edges.items():
                score = gain + tables[i+1][dest]
                require(v <= score if domain.minimize else v >= score, "E_BOUND", loc, "valid bound", a)
                require(a != chosen or v == score, "E_RECOVERY", loc, "tight action", a)
    rebuilt = certificate(domain, scale, tables, policies)
    require(identity("bellman", rebuilt) == identity("bellman", answer),
            "E_EVIDENCE", "/answers", "exact policy and path", "mismatch")
    if candidate is not None:
        path = domain.submission(candidate, tables[0][domain.initial])
        require([e["action"] for e in rebuilt["path"]] == [a for _, a, _, _ in path],
                "E_EVIDENCE", "/candidate", "submitted recovery", "mismatch")
    return domain, scale
