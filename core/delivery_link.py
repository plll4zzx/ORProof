"""Host-side links from separately reviewed source rules to a concrete fixed decision."""
from core.intent import inventory, require, review_decisions
from core.math import fields, identity

SUBJECT = "orproof.delivery-subject.v1"
SUBMISSION = "orproof.delivery-submission.v1"


def subject(current, statements):
    binding = current.projection
    require(binding is not None and binding.source["purpose"] == "common_feasibility",
            "E_SCOPE", "/projection")
    index = current.index()
    clauses, excluded = {}, []
    for name, root in binding.roots.items():
        scope = inventory(root, statements)
        for role, clause in binding.source["clauses"].items():
            if clause["scenario"] != name:
                continue
            path = "/clauses/"+role
            record = scope["rules"][clause["rule"]["key"]]
            require(clause["rule"] == record["rule"] and set(clause["original_terms"]) == set(record["terms"])
                    and clause["fields"] == record["data"], "E_TRACE", path)
            if clause["mode"] == "outside_feasibility":
                require(record["rule"]["hardness"] == "objective", "E_OBJECTIVE", path)
                excluded.append(role)
            entry = dict(record, scenario=name, snapshot=root.snapshot, root=root.id,
                         projection=clause["mode"], rows=clause["rows"], units=clause["units"])
            clauses[role] = dict(entry, id=identity("delivery-clause.v1", entry))
        require({v["rule"]["key"] for v in clauses.values() if v["scenario"] == name}
                == set(scope["rules"]), "E_TRACE", "/clauses")
    snapshots = {k:v.snapshot for k,v in binding.roots.items()}
    payload = dict(schema=SUBJECT, task=current.task_ref, revision=current.id,
                   program=index["program_ref"], contract=index["contract_ref"], binding=binding.id,
                   purpose=binding.source["purpose"], quantifier=index["quantifier"],
                   axes=dict(orders=list(binding.base.orders), buckets=list(binding.base.buckets)),
                   snapshots=snapshots, rules=clauses, excluded_objectives=sorted(excluded))
    return dict(payload, id=identity(SUBJECT, payload))


def _decision(axes, matrix):
    if matrix is None:
        return None
    require(type(matrix) is list and len(matrix) == len(axes["orders"])
            and all(type(row) is list and len(row) == len(axes["buckets"])
                    and all(type(x) is int and x >= 0 for x in row) for row in matrix),
            "E_SHAPE", "/decision")
    return [x for row in matrix for x in row]


def preflight(scope, book, expected, submission):
    """Neither the execution report nor the proposal can set the review policy."""
    pending, declined, _ = review_decisions(scope, book, expected)
    fields(submission, "/submission", ("schema", "subject", "purpose", "quantifier", "snapshots",
                                        "axes", "decision"))
    require(submission["schema"] == SUBMISSION, "E_SCHEMA", "/submission")
    require(submission["purpose"] == scope["purpose"], "E_OBJECTIVE", "/purpose")
    require(submission["quantifier"] == scope["quantifier"], "E_SCOPE", "/quantifier")
    require(submission["snapshots"] == scope["snapshots"], "E_STALE", "/snapshots")
    require(submission["axes"] == scope["axes"], "E_PARAMETER_MAP", "/axes")
    require(submission["subject"] == scope["id"], "E_BINDING", "/submission/subject")
    _decision(scope["axes"], submission["decision"])
    return dict(pending=sorted(pending), declined=sorted(declined), excluded=scope["excluded_objectives"],
                review=expected, authority="unverified", release="withheld")


def check_delivery(scope, submission, run):
    """Take only a freshly executed and proved task report from the host."""
    proof, execution, compiled = run["proof"], run["execution"], run["compiled"]
    require(all(compiled[k+"_ref"] == scope[k] for k in ("task", "revision", "program", "contract"))
            and proof["task"] == scope["task"] and proof["revision"] == scope["revision"]
            and proof["binding"] == scope["binding"] == execution["projection"]["binding"],
            "E_BINDING", "/execution")
    require(proof["status"] == "proved" and proof["scope"] == "original_common_feasibility"
            and proof["business_optimality"] == "open" and proof["publication"] == "withheld"
            and execution["projection"]["quantifier"] == scope["quantifier"],
            "E_SCOPE", "/proof")
    # Equal expressions in different scenarios still need distinct origins.
    rows = {key: [] for key in scope["rules"]}
    seen = set()
    for clause in proof["correspondence"]["clauses"]:
        path = "problem"+clause["path"]
        origin = compiled["origin_map"].get(path, {})
        key = origin.get("clause")
        require(key in rows and path not in seen, "E_TRACE", "/origins")
        record = scope["rules"][key]
        require(origin["scenario"] == record["scenario"] == clause["scenario"]
                and origin["snapshot"] == record["snapshot"] and origin["term"] == clause["term"]
                and origin["path"] == clause["source"], "E_TRACE", "/origins/"+key)
        rows[key].append(clause["rule"])
        seen.add(path)
    for key, record in scope["rules"].items():
        require(rows[key] == record["rows"], "E_TRACE", "/rows/"+key)
    flat = _decision(scope["axes"], submission["decision"])
    status = "no_common_decision" if flat is None else "common_witness"
    require(execution["projection"]["status"] == status == proof["original"]["conclusion"],
            "E_DECISION", "/decision")
    require(flat == execution["projection"]["decision"] == proof["original"]["decision"],
            "E_DECISION", "/decision")
    return dict(projected_rows=len(seen), trace=identity("execution", execution),
                implementation=execution["implementation"]["id"],
                proof=proof["id"], decision=identity(SUBMISSION, submission),
                result=execution["projection"]["status"], family="open", business_optimality="open")
