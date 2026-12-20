"""Check a simultaneous column permutation on the whole finite decision box."""
from core.math import canonical, fields, identity
from core.problem.domain import decision_domain
from core.revision import require


def check(before, after, spec, point, *, limit=4096):
    fields(spec, "/map", ("order", "parameters", "decisions"))
    a, b = before.instance, after.instance
    require(a.problem.id == b.problem.id and before.units == after.units, "E_SCOPE", "/map/problem",
            "common problem and units", "different")
    order = spec["order"]
    require(type(order) is list and all(type(i) is int for i in order)
            and sorted(order) == list(range(len(order))), "E_MAP", "/map/order", "permutation", order)
    inverse = [0] * len(order)
    for j, i in enumerate(order):
        inverse[i] = j
    params = dict(a.parameters)
    decisions = {d.name for d in a.problem.decisions}
    for role, names in (("parameters", set(params)), ("decisions", decisions)):
        chosen = spec[role]
        require(type(chosen) is list and chosen and all(type(s) is str and s in names for s in chosen)
                and len(set(chosen)) == len(chosen), "E_MAP", "/map/"+role, "distinct fields", chosen)

    def remap(data, role, indices):
        out = dict(data)
        for name in spec[role]:
            v = data[name]
            require(type(v) in (list, tuple) and len(v) == len(order), "E_MAP", "/map/"+name,
                    "vector matching permutation", "different")
            out[name] = tuple(v[i] for i in indices)
        return out

    require(remap(params, "parameters", order) == dict(b.parameters) and
            remap(dict(b.parameters), "parameters", inverse) == params,
            "E_MAP", "/map/parameters", "consistent column data", "different")
    domain, target = decision_domain(a, limit), decision_domain(b, limit)
    require(domain and target and domain[0] == target[0], "E_BUDGET", "/map/domain",
            "equally sized finite decision boxes within limit", limit)
    best = None
    for x in domain[1]:
        y = remap(x, "decisions", order)
        origin, mapped = a.evaluate(x), b.evaluate(y)
        require(remap(y, "decisions", inverse) == x and origin == mapped, "E_MAP",
                "/map/decision", "inverse, feasibility and objective preserved", "different")
        if origin.feasible:
            better = min if origin.direction == "minimize" else max
            best = origin.objective if best is None else better(best, origin.objective)
    # Injectivity plus equal finite cardinalities supplies coverage in reverse.
    original = a.evaluate(point)
    require(original.feasible and original.objective == best, "E_EVIDENCE", "/map/point",
            "optimal source witness", "not established")
    witness = remap(point, "decisions", order)
    require(b.evaluate(witness) == original, "E_MAP", "/map/witness", "preserved decision", "different")
    data = dict(scope="finite_instance_optimum", source=before.id, target=after.id,
                mapping=spec, inverse=inverse, checked=domain[0], objective=canonical(best),
                point={k: canonical(v) for k, v in witness.items()}, unchanged_feasible=b.evaluate(point).feasible,
                verification="exact_enumeration", program_theorem="open")
    return dict(data, id=identity("orproof.permutation.v1", data))
