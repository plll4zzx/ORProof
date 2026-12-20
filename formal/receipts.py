"""Audit indexes. A saved receipt never authorizes execution or replaces proof replay."""
from core.math import SEMANTICS, identity
from .kernel import ROOT, digest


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
