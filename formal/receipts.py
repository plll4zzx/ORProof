"""Audit indexes. A saved receipt never authorizes execution or replaces proof replay."""
from core.math import SEMANTICS, identity
from .kernel import APPROVED_AXIOMS, ROOT, audit_result, digest, valid_declarations


def valid_audit(names, axioms):
    """Only complete canonical audits of the current declaration list may be cached."""
    return (valid_declarations(names) and type(axioms) is dict and set(axioms) == set(names)
            and all(type(deps) is list and all(type(d) is str and d in APPROVED_AXIOMS for d in deps)
                    and deps == sorted(set(deps)) for deps in axioms.values()))


def checked_result(result, names):
    """Check the backend's success claim against the declaration transcript."""
    if type(result) is tuple and len(result) == 3:
        status, axioms, log = result
        if type(status) is str and type(axioms) is dict and type(log) is str:
            if status in ("open", "lean_error", "incomplete_audit", "forbidden_axiom"):
                return result
            if (status == "accepted" and valid_audit(names, axioms)
                    and audit_result(0, log, names) == (status, axioms)):
                return result
    return "unknown", {}, ""


def statement(source, name):
    start = source.index(f"theorem {name} ")
    return source[start:source.index(" := by", start)]


def index(report):
    graph = report["graph"]
    scope = graph["scope"]
    goal = {key: scope[key] for key in ("problem", "program", "contract", "domain", "actions")}
    goal.update(semantics=SEMANTICS, computation=scope["computation"])
    abstract = dict(id=identity("abstract-goal.v1", goal), **goal)
    root = graph["root"]
    bundle = identity("loop-graph", graph)
    backend = dict(bundle_ref=bundle, goal=abstract["id"], root=root,
                   expected_type=statement(report["target_source"], root),
                   target_sha256=scope["target_sha256"], environment=report.get("toolchain"),
                   audit=digest((ROOT / "ORProof/Audit.lean").read_text(encoding="utf8")))
    accepted = report["status"] == "kernel_loop_checked"
    backend.update(id=identity("lean-theorem.v1", backend), status="proved" if accepted else
                   "unknown" if report["status"] == "unknown" else "open", axioms=report.get("axioms", {}))
    gaps = dict(source_to_core="trusted", core_to_lean="trusted", python_to_lean="open",
                runtime_cost="open", membership="open")
    return dict(schema="orproof.receipt.v1", abstract=abstract, backend=backend,
                rule=scope["rule"], translations=gaps)
