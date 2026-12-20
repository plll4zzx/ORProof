"""Compose typed research directories and invalidate uses of versioned inputs.

Only the host adds records, in dependency order. Impact analysis never upgrades
a proposal to a fact, nor edits the evidence of a historical run.
"""
from copy import deepcopy

from core.knowledge import Catalog
from core.math import Diagnostic, fields, identity


def directory(*catalogs, withdrawn=()):
    spec = dict(schema="orproof.catalog.v1", predicates={}, entries=[])
    for raw in catalogs:
        # Check each catalog independently before merging its namespace.
        Catalog(raw)
        for name, sorts in raw["predicates"].items():
            if spec["predicates"].setdefault(name, sorts) != sorts:
                raise Diagnostic("E_SORT", "/predicates/"+name, "consistent signatures", sorts)
        spec["entries"].extend(raw["entries"])
    return Catalog(spec, withdrawn)


def lookup(catalog, facts, goal, ref):
    """Both indexes must yield the same complete or partial instance."""
    reverse = [r for r in catalog.search(facts, goal) if r["entry"] == ref]
    if len(reverse) != 1:
        raise Diagnostic("E_BINDING", "/query", "one versioned match", ref)
    match = reverse[0]
    forward = [r for r in catalog.search(facts)
               if r["entry"] == ref and r["conclusion"] == list(goal)]
    if match["matched"] and match not in forward:
        raise Diagnostic("E_BINDING", "/query", "same forward and reverse binding", ref)
    return dict(entry=ref, revision=match["revision"], status=match["status"],
                matched=match["matched"], outstanding=match["outstanding"],
                blockers=list(match["blockers"]), goal=list(goal), forward=match in forward)


class Dependencies:
    """An append-only DAG. Leaf keys include the scope in which a change applies."""
    def __init__(self, catalog):
        self._nodes = {}
        self._inputs = {}
        self._withdrawn = frozenset(catalog.withdrawn)

        def visit(ref):
            if ref in self._nodes:
                return
            entry = catalog.entries[ref]
            for dep in entry.dependencies:
                visit(dep)
            self.add(ref, "entry", entry.revision, entry.dependencies)

        for ref in catalog.entries:
            visit(ref)

    def add(self, ref, kind, revision, requires=()):
        parents = sorted(set(requires))
        if any(p not in self._nodes for p in parents):
            raise Diagnostic("E_DEPENDENCY", "/requires", "earlier dependencies", parents)
        record = dict(kind=kind, revision=revision, requires=parents)
        if self._nodes.setdefault(ref, record) != record:
            raise Diagnostic("E_REVISION", "/dependencies", "distinct key for changed resource", ref)
        return ref

    def source(self, ref, kind, value):
        digest = identity("research.input."+kind, value)
        self.add(ref, kind, digest)
        self._inputs[ref] = kind
        return ref

    def snapshot(self):
        return deepcopy(self._nodes)

    def impact(self, changes):
        """Explain every invalidated path. New content is not a verified replacement."""
        fields(changes, "/changes", ("withdrawn", "replace"))
        removed, updates = changes["withdrawn"], changes["replace"]
        if (type(removed) is not list or type(updates) is not dict
                or not all(type(s) is str for s in removed) or len(removed) != len(set(removed))):
            raise Diagnostic("E_TYPE", "/changes", "unique refs and source replacements", changes)
        causes = {}
        for ref in sorted(self._withdrawn.union(removed)):
            if ref not in self._nodes or self._nodes[ref]["kind"] != "entry":
                raise Diagnostic("E_ENTRY", "/withdrawn", "registered version", ref)
            causes[ref] = [ref]
        for ref, value in updates.items():
            if ref not in self._inputs:
                raise Diagnostic("E_DEPENDENCY", "/replace", "known source", ref)
            if identity("research.input."+self._inputs[ref], value) != self._nodes[ref]["revision"]:
                causes[ref] = [ref]
        affected, retained = [], []
        for ref, node in self._nodes.items():
            lost = sorted({origin for p in node["requires"] for origin in causes.get(p, ())})
            if lost:
                causes[ref] = sorted(set(lost+causes.get(ref, [])))
            if node["kind"] == "instance":
                (affected if ref in causes else retained).append(ref)
        return dict(invalidated=affected, retained=retained, causes=causes)
