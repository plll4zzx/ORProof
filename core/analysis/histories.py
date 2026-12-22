"""Executable lookup tables for deterministic decisions on finite histories."""
from core.analysis.scopes import SCHEMA, array, history_domain, inspect_scope
from core.math import fields, identity
from core.revision import require


def compile_scope(scope):
    fields(scope, "", ("schema", "model"))
    model = scope["model"]
    require(scope["schema"] == SCHEMA and type(model) is dict and model.get("kind") == "histories",
            "E_CAPABILITY", "/model", "finite histories", "other scope")
    domain = history_domain(model)
    keys = []
    for name, ids in sorted(domain.axes, key=lambda axis: axis[0]):
        slot = model["decisions"][name]
        signals = domain.paths[ids[0]]
        keys.append(dict(choice=dict(name=name, stage=slot["stage"], values=slot["values"]),
                         visible=[[k, signals[k]] for k in domain.groups[name]["visible"]]))
    return domain, keys


def execute(domain, keys, table):
    """Only the visible fields participate in the lookup, including on tied histories."""
    require(type(table) is list and len(table) == len(keys), "E_COVERAGE", "/table", len(keys), "wrong width")
    lookup = {}
    for k, value in zip(keys, table):
        choice = k["choice"]
        require(type(value) is int and value in choice["values"], "E_ACTION", "/table",
                "allowed integer", value)
        lookup[choice["name"], tuple(v for _, v in k["visible"])] = value
    return [{name: lookup[name, tuple(path[s] for s in domain.groups[name]["visible"])]
             for name in sorted(domain.groups)} for path in domain.paths]


def answer(domain, keys, table):
    policy = execute(domain, keys, table)
    return dict(table=table, outcomes=[[[k, v] for k, v in row.items()] for row in policy],
                value=[[v.numerator, v.denominator] for v in domain.score(policy)])


def solve(scope, candidate=None):
    domain, keys = compile_scope(scope)
    result = inspect_scope(scope, candidate)["result"]
    if candidate is not None:
        policies = candidate["policies"]
    else:
        policies = [p["witness"] for p in result["front"]]
        if result["request"] == "efficient_point":
            policies = policies[:1]
    axes = sorted(domain.axes, key=lambda axis: axis[0])
    rows = []
    for policy in policies:
        table = [policy[ids[0]][name] for name, ids in axes]
        row = answer(domain, keys, table)
        require([dict(r) for r in row["outcomes"]] == policy, "E_FUTURE", "/policy",
                "one action per visible history", "inconsistent outcomes")
        rows.append(row)
    return rows


def reconstruct(scope, candidate, rows):
    """Re-evaluate the submitted tables, without searching for competing policies."""
    domain, keys = compile_scope(scope)
    checked = []
    for row in array(rows, "/answers", 1024):
        fields(row, "/answers", ("table", "outcomes", "value"))
        checked.append(answer(domain, keys, row["table"]))
    require(identity("answers", checked) == identity("answers", rows),
            "E_EVIDENCE", "/answers", "reconstructed outputs and scores", "mismatch")
    if candidate is not None:
        policies = [[dict(r) for r in row["outcomes"]] for row in checked]
        require(identity("candidate", dict(policies=policies)) == identity("candidate", candidate),
                "E_EVIDENCE", "/candidate", "exact submitted policies", "mismatch")
    return domain, keys
