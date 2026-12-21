"""Link original text and model terms to externally retained, synthetic review decisions."""
from dataclasses import asdict

from core.math import Diagnostic, fields, identity

REQUEST = "orproof.intent.v1"
REVIEW = "orproof.intent-review.v1"


def require(ok, code, path):
    if not ok:
        raise Diagnostic(code, path, "matching host review", "invalid")


def inventory(root, sources):
    """Bind each clause to a host-provided original statement and typed expressions."""
    terms = (*root.instance.problem.constraints, *root.objectives)
    by_path = {t.path: t.id for t in terms}
    require(len(by_path) == len(terms), "E_DUPLICATE", "/terms")
    objectives = {t.path for t in root.objectives}
    reverse = {path: [] for path in by_path}
    data, records = {}, {}
    fields(sources, "/sources", (c.rule.key for c in root.clauses))
    for clause in root.clauses:
        rule = clause.rule
        loc = "/rules/"+rule.key
        source = sources[rule.key]
        fields(source, loc, ("reference", "statement", "document"))
        require(source["reference"] == rule.source and type(source["statement"]) is str
                and source["statement"].strip() and type(source["document"]) is str
                and len(source["document"]) == 64 and set(source["document"]) <= set("0123456789abcdef"), "E_SOURCE", loc)
        require(len(set(clause.original_terms)) == len(clause.original_terms)
                and len(set(clause.data_fields)) == len(clause.data_fields), "E_DUPLICATE", loc)
        links = {}
        for path in clause.original_terms:
            require(path in by_path and (rule.hardness != "hard" or path not in objectives)
                    and (rule.hardness != "objective" or path in objectives), "E_TRACE", loc)
            links[path] = by_path[path]
            reverse[path].append(rule.key)
        for name in clause.data_fields:
            require(type(name) is str and name.strip(), "E_TRACE", loc)
            data.setdefault(name, []).append(rule.key)
        entry = dict(rule=asdict(rule), statement=identity("statement.v1", source),
                     terms=links, data=list(clause.data_fields))
        records[rule.key] = dict(entry, id=identity("clause.v1", entry))
    require(all(reverse.values()), "E_TRACE", "/terms")
    subject = dict(schema=REQUEST, snapshot=root.snapshot, root=root.id, rules=records,
                   terms=reverse, fields=data)
    return dict(subject, id=identity(REQUEST, subject))


def review_decisions(scope, book, expected):
    """The book is separate from the task. It cannot authorize production or repairs."""
    require(identity(REVIEW, book) == expected, "E_EVIDENCE", "/review")
    fields(book, "/review", ("schema", "purpose", "subject", "decisions"))
    require(book["schema"] == REVIEW and book["purpose"] == "synthetic_analysis", "E_SCOPE", "/review")
    require(scope["id"] == book["subject"], "E_BINDING", "/subject")
    fields(book["decisions"], "/decisions", scope["rules"])
    pending, declined, hard = [], [], set()
    for key, record in scope["rules"].items():
        rule, decision = record["rule"], book["decisions"][key]
        loc = "/decisions/"+key
        fields(decision, loc, ("owner", "clause", "status"))
        require(decision["clause"] == record["id"] and decision["owner"] == rule["owner"],
                "E_AUTHORITY", loc)
        require(decision["status"] in ("simulated", "pending", "declined"), "E_SCOPE", loc)
        if rule["hardness"] == "hard":
            hard.add(key)
        if decision["status"] == "declined":
            declined.append(key)
        elif decision["status"] != "simulated" or rule["approval"] != "synthetic":
            pending.append(key)
    return pending, declined, hard


def audit(root, sources, forms, book, expected):
    scope = inventory(root, sources)
    pending, declined, hard = review_decisions(scope, book, expected)
    encodings = {}
    for form in forms:
        require(form.root.id == root.id and form.name not in encodings, "E_BINDING", "/formulations")
        missing = sorted(link.rule for link in form.links if link.rule in hard and link.treatment == "relaxed")
        trace = form.trace()
        encodings[form.name] = dict(id=form.id, missing_hard=missing, rows=trace["rows"],
                                    links={link.rule: dict(treatment=link.treatment, rows=list(link.rows))
                                           for link in form.links})
    require(bool(encodings), "E_TRACE", "/formulations")
    return dict(inventory=scope, review=expected, decisions=book["decisions"], pending=sorted(pending),
                declined=sorted(declined), formulations=encodings, authority="unverified", release="withheld", acceptance="open")


def omitted_witness(root, form, point):
    """A relaxed optimum can still violate original terms. Re-evaluate the supplied point."""
    require(root.id == form.root.id and form.relation == "relaxation", "E_RELATION", "/formulation")
    omitted = {link.rule for link in form.links if link.treatment == "relaxed"}
    result = root.evaluate(point)
    require(set(result["failed_rules"]) <= omitted, "E_RECOVERY", "/point")
    return dict(form=form.id, point=point, failed_rules=result["failed_rules"],
                failed_terms=result["failed_terms"], original_feasible=result["feasible"])
