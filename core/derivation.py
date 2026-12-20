"""Host-built, topologically ordered proof dependencies. No graph loader or verdict import."""
from collections import defaultdict
from copy import deepcopy

from core.math import Diagnostic, identity


class Derivation:
    def __init__(self):
        self.nodes = {}
        self.goals = {}

    def key(self, kind, statement, parents):
        ids = []
        for p in parents:
            if p not in self.nodes:
                raise Diagnostic("E_DEPENDENCY", "/parents", "earlier node in this revision", p)
            ids.append(self.nodes[p]["id"])
        return identity("derivation.v1", [kind, statement, ids])

    def add(self, name, kind, statement, status, parents=(), **details):
        if name in self.nodes:
            raise Diagnostic("E_DUPLICATE", "/nodes", "unique node name", name)
        parents = tuple(parents)
        key = self.key(kind, statement, parents)
        # Failed attempts cannot have the same evidence identity as accepted ones.
        self.nodes[name] = dict(kind=kind, statement=deepcopy(statement), parents=list(parents), status=status,
                                key=key, id=identity("evidence.v1", [key, status]), **details)
        return name

    def entry(self, catalog, ref):
        name = "entry/" + ref
        if name in self.nodes:
            return name
        item = catalog.entries[ref]
        parents = [self.entry(catalog, dep) for dep in item.dependencies]
        if ref in catalog.withdrawn:
            status = "withdrawn"
        elif item.kind in ("conjecture", "observation") or any(
                self.nodes[p]["status"] != "available" for p in parents):
            status = "blocked"
        else:
            status = "available"
        return self.add(name, "declaration", dict(ref=ref, revision=item.revision, kind=item.kind,
                        source=item.source, theorem_ref=item.theorem_ref), status, parents)

    def resolve(self, name, claim, alternatives):
        """Each proof must target exactly the host goal. Keep unused alternatives visible."""
        alternatives = tuple(alternatives)
        if not alternatives:
            raise Diagnostic("E_COVERAGE", "/goals/" + name, "at least one proof path", [])
        selected = None
        pending = False
        for ref in alternatives:
            row = self.nodes.get(ref)
            if (not row or row["kind"] != "application" or
                    identity("claim", row["statement"]["claim"]) != identity("claim", claim)):
                raise Diagnostic("E_SCOPE", "/goals/" + name, "application for this exact goal", ref)
            if row["status"] == "proved" and selected is None:
                selected = ref
            pending |= row["status"] == "unknown"
        status = "proved" if selected else "unknown" if pending else "open"
        node = self.add("goal/" + name, "resolution", claim, status,
                        [selected] if selected else alternatives)
        self.goals[name] = dict(id=self.nodes[node]["id"], status=status, selected=selected,
                                alternatives=list(alternatives))

    def impact(self, roots):
        """A compact reverse DAG includes every dependency path, even across diamonds."""
        reverse = defaultdict(list)
        for name, row in self.nodes.items():
            for p in row["parents"]:
                reverse[p].append(name)
        work = list(roots)
        edges = {}
        while work:
            ref = work.pop()
            if ref not in edges and ref in self.nodes:
                edges[ref] = sorted(reverse[ref])
                work.extend(edges[ref])
        return edges

    def changes(self, old):
        before, after = old.nodes, self.nodes
        changed, retained = {}, []
        for name in sorted(before.keys() & after.keys()):
            x, y = before[name], after[name]
            if x["id"] == y["id"]:
                retained.append(name)
                continue
            causes = [p for p in sorted(set(x["parents"]) | set(y["parents"]))
                      if p not in x["parents"] or p not in y["parents"] or before[p]["id"] != after[p]["id"]]
            changed[name] = dict(previous=x["id"], current=y["id"], parents=causes,
                                 statement_changed=identity("statement", x["statement"]) !=
                                 identity("statement", y["statement"]))
        return dict(added=sorted(after.keys()-before.keys()), removed=sorted(before.keys()-after.keys()),
                    changed=changed, unchanged=retained)
