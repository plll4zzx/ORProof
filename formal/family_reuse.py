"""Import a checked library into each new translation. Never import a program proof."""
import re

from core.math import identity
from core.revision import require
from formal import family_graph as family, family_parts, kernel


class Library:
    """One independently compilable prefix of the operator-pinned proof files."""

    def modules(self, source, names, scope):
        node = dict(stage="library", scope=scope, depends=None, source=kernel.digest(source),
                    declarations=names)
        node["key"] = identity("family-module.v1", node)
        yield node, source


def partition(sections, profile, count):
    header, _, fragments, _, _ = sections
    require(type(count) is int and 0 < count <= len(profile["proof"]) == len(fragments)-1,
            "E_SCOPE", "/shared", "nonempty prefix excluding the source bridge", count)
    library = "\n".join([header, *fragments[:count]])
    # Only a hint for splitting the allowlist. Lean must emit precisely both
    # partitions and the single-file replay must agree on every declaration.
    shared = re.findall(r"^run_cmd ORProof.audit `([.\w']+)[ \t]*$", library, re.M)
    tail = [n for n in profile["declarations"] if n not in shared]
    roots = {profile["namespace"]+"."+k for k in family.roots(profile)}
    require(kernel.valid_declarations(shared) and set(shared) <= set(profile["declarations"])
            and roots <= set(tail), "E_SCOPE", "/shared", "library audits without roots", "mismatch")
    return library, shared, tail


class Session(family_parts.Session):
    def __init__(self, work, binding):
        super().__init__(work, binding)
        self.rows = []

    def _revision(self, root, source, names):
        path = self.work/"Revision.lean"
        path.write_bytes(source.encode("utf8"))
        run = kernel.lake(root, "env", "lean", "--root="+str(self.work), str(path), module_dir=self.work)
        return (*kernel.audit_result(run.returncode, run.stdout, names), run.stdout)

    def check(self, sections, profile, current, version):
        count = self.binding["shared"]
        library, shared, tail = partition(sections, profile, count)
        parent = self.rows[-1]["revision"] if self.rows else None
        require(self.work is not None and current.index()["parent"] == parent, "E_VERSION",
                "/session", "direct parent in local session", "mismatch")
        _, checked = self.audit(Library(), library, shared, current.task_ref, version,
                                actions=profile["context"]["actions"])
        node, = self.graph
        key = node["key"]
        source = f"import Part{key}\n" + family.assemble(sections, skip=count)
        status, audit, log = kernel.audited_module(kernel.ROOT, source, tail, backend=self._revision)
        require(self._seal(key, checked) == self._cache[key][1] and not checked.keys() & audit.keys(),
                "E_EVIDENCE", "/session", "sealed library and disjoint revision", "mismatch")
        revision = dict(stage="revision", revision=current.id, depends=key,
                        source=kernel.digest(source), declarations=tail)
        revision["key"] = identity("family-module.v1", revision)
        self.rows.append(dict(revision=current.id, modules=[node, revision], hits=self.reused,
                              modules_checked=1 if self.reused else 2,
                              cold_bytes=len(family.assemble(sections).encode()),
                              bytes_checked=len(source.encode()) + (0 if self.reused else len(library.encode()))))
        return status, checked | audit, log
