"""Typed goal-directed research routes. Discovery confers no proof authority."""
from core.math import Diagnostic, identity


def methods_for(index, facts, goal):
    """Join reverse instances with their compatible forward bindings, retaining gaps."""
    known = [r for r in index.search(facts) if r["kind"] == "method"]
    seen = {}
    for row in index.search(facts, goal):
        if row["kind"] != "method":
            continue
        env = row["substitution"]
        forward = any(f["entry"] == row["entry"] and f["revision"] == row["revision"]
                      and f["matched"] == row["matched"]
                      and all(env.get(k) == v for k, v in f["substitution"].items()) for f in known)
        if row["matched"] and not forward:
            raise Diagnostic("E_BINDING", "/query", "compatible forward substitution", row["entry"])
        key = identity("method.instance", [row["entry"], row["revision"], env, goal])
        match = dict(row, goal=list(goal), forward=forward, instance=key)
        for field in ("dependencies", "blockers", "examples", "counterexamples"):
            match[field] = list(row[field])
        if seen.setdefault(key, match) != match:
            raise Diagnostic("E_BINDING", "/query", "unique route instance", key)
    return sorted(seen.values(), key=lambda r: (r["entry"], r["instance"]))
