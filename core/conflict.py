"""Irreducible row conflicts on a fixed finite domain, with one witness per deletion."""
from core.semantics import points, read, require, source_value


def diagnose(raw):
    data = read(raw)
    rows = {(s["name"], r["rule"]): f"/scenarios/{i}/rows/{j}"
            for i, s in enumerate(data["scenarios"]) for j, r in enumerate(s["rows"])}
    rejected = {key: [] for key in rows}
    domain = list(points(data))
    counts = []
    for index, point in enumerate(domain):
        failures, _ = source_value(data, point)
        if not failures:
            return dict(status="feasible")
        counts.append(len(failures))
        for item in failures:
            rejected[item["scenario"], item["rule"]].append(index)

    # Keep a row iff removing it makes a point feasible in the current
    # subsystem. Further deletions cannot invalidate that witness.
    members = []
    for key in reversed(list(rows)):
        blockers = rejected[key]
        witness = next((i for i in blockers if counts[i] == 1), None)
        if witness is None:
            for i in blockers:
                counts[i] -= 1
            continue
        members.append(dict(scenario=key[0], rule=key[1], source=rows[key],
                            point=list(domain[witness])))
    require(members and min(counts) > 0, "/conflict", "complete exclusion", "uncovered")
    return dict(status="irreducible", members=members[::-1], rows=len(rows),
                domain=len(domain), order="reverse_source", scope="subsystem_with_original_box",
                minimum_cardinality="open", repair_cost="open", authorization="none")


def verify(ir, report, best):
    """Check source locations and deletions against independently lowered terms."""
    if best is not None:
        require(report == dict(status="feasible"), "/conflict", "feasible", "unexpected conflict")
        return
    require(report["status"] == "irreducible", "/conflict", "infeasible", report["status"])
    origins = {f"/scenarios/{i}/rows/{j}": (name, rule)
               for i, (name, rules) in enumerate(ir.links) for j, rule in enumerate(rules)}
    members = report["members"]
    indices = {source: i for i, source in enumerate(origins)}
    selected = {m["source"] for m in members}
    require(len(selected) == len(members) > 0, "/conflict", "distinct rows", "missing or duplicate")
    for member in members:
        path = member["source"]
        key = member["scenario"], member["rule"]
        require(origins.get(path) == key, "/conflict/source", "original clause", key)
        point = member["point"]
        require(len(point) == len(ir.order), "/conflict/point", "all variables", len(point))
        checks = ir.instance.evaluate(dict(zip(ir.order, point))).constraints
        require(all(checks[indices[k]] == (k != path) for k in selected),
                "/conflict/point", "violates only the omitted member within the subsystem", key)
