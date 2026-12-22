"""Stage the trusted family translation without splitting or parsing user text."""
from functools import partial
from hashlib import sha256

from core.math import identity
from core.revision import require
from formal import kernel


def _audits(names):
    return "".join(f"run_cmd ORProof.audit `{n}\n" for n in names)


class Partition:
    def __init__(self):
        self.blocks = []
        self.cursor = (1, 0, 0, 0)

    def mark(self, label, chunks, names, checks):
        i, j, k, l = self.cursor
        self.header = chunks[0]
        self.blocks.append((label, "".join(chunks[i:]), names[j:],
                            "".join(checks.body[k:]), ["host_"+n for n in checks.goals[l:]]))
        self.cursor = tuple(map(len, (chunks, names, checks.body, checks.goals)))

    def modules(self, source, names, scope):
        # Account for every byte and declaration of the independent single-file proof.
        actual = [n for _, _, ns, _, _ in self.blocks for n in ns]
        hosts = [n for _, _, _, _, ns in self.blocks for n in ns]
        header = "import ORProof.Expected\n"+self.header
        original = (header + "".join(b[1] for b in self.blocks) + _audits(actual)
                    + "\n" + "".join(b[3] for b in self.blocks))
        require(source == original and kernel.valid_declarations(names) and names == actual+hosts,
                "E_EVIDENCE", "/partition", "complete ordered translation", "mismatch")
        parent = None
        for label, body, ns, checks, goals in self.blocks:
            imports = "" if parent is None else f"import Part{parent}\n"
            text = header + body + _audits(ns) + "\n" + checks
            node = dict(stage=label, scope=scope, depends=parent, source=kernel.digest(text),
                        declarations=ns+goals)
            parent = node["key"] = identity("family-module.v1", node)
            yield node, imports+text


class Session:
    """Only the immediate parent's audited modules are eligible. None means cold."""

    def __init__(self, work, binding):
        self.work, self.binding = work, binding
        self.graph, self.reused, self._cache = [], [], {}

    def _path(self, key, suffix):
        return self.work / ("Part"+key+suffix)

    def _seal(self, key, axioms):
        artifact = self._path(key, ".olean")
        require(artifact.is_file() and not artifact.is_symlink(), "E_EVIDENCE",
                "/module", "local compiled dependency", "missing")
        return identity("family-artifact.v1", [key, sha256(artifact.read_bytes()).hexdigest(), axioms])

    def _compile(self, key, root, source, names):
        path = self._path(key, ".lean")
        path.write_bytes(source.encode("utf8"))
        run = kernel.lake(root, "env", "lean", "--root="+str(self.work), "-o",
                          str(path.with_suffix(".olean")), str(path), module_dir=self.work)
        return (*kernel.audit_result(run.returncode, run.stdout, names), run.stdout)

    def audit(self, parts, code, names, task, version, *, actions="all"):
        scope = identity("family-scope.v1", dict(binding=self.binding, task=task, actions=actions,
                         toolchain=version, policy=sorted(kernel.APPROVED_AXIOMS)))
        modules = list(parts.modules(code, names, scope))
        self.graph, self.reused = [node for node, _ in modules], []
        if self.work is None:
            status, axioms, _ = kernel.audited_module(kernel.ROOT, code, names)
            return status, axioms
        require(kernel.transport.get() is None, "E_SCOPE", "/session", "local Lean session", "isolated")
        previous, self._cache = self._cache, {}
        checked, axioms = {}, {}
        for node, text in modules:
            key, decls = node["key"], node["declarations"]
            if key in previous:
                audit, seal = previous[key]
                require(kernel.valid_audit(decls, audit) and seal == self._seal(key, audit),
                        "E_EVIDENCE", "/module", "unchanged audited dependency", "mismatch")
                self.reused.append(key)
            else:
                status, audit, _ = kernel.audited_module(kernel.ROOT, text, decls,
                                                         backend=partial(self._compile, key))
                require(status == "accepted", "E_PROOF", "/"+node["stage"], "complete Lean audit", status)
                seal = self._seal(key, audit)
            checked[key] = audit, seal
            axioms.update(audit)
        require(kernel.valid_audit(names, axioms) and all(self._seal(k, a) == s for k,(a,s) in checked.items()),
                "E_EVIDENCE", "/session", "all modules unchanged", "mismatch")
        self._cache = checked
        return "accepted", axioms
