"""Session-local Lean proof modules. Only the host generator supplies declarations."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from uuid import uuid4

from core.math import Diagnostic, identity
from formal import kernel

IMPORTS = ("BranchBound", "Mps", "SymbolicMap", "FixedMap", "Semantics",
           "Optimization", "Loop", "Transform", "Audit")
HEADER = """open ORProof ORProof.Semantics ORProof.FixedMap ORProof.SymbolicMap ORProof.Mps ORProof.BranchBound
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
"""


def context(version):
    files = [kernel.ROOT/"lean-toolchain", kernel.ROOT/"lakefile.toml"]
    for name in IMPORTS:
        files.extend((kernel.ROOT/"ORProof"/(name+".lean"),
                      kernel.ROOT/".lake/build/lib/lean/ORProof"/(name+".olean")))
    for name in ("kernel", "branch_cache", "branch_bound", "symbolic_map", "mps", "semantics"):
        files.append(kernel.ROOT/(name+".py"))
    return identity("branch-context.v1", [version, HEADER,
                    [(p.relative_to(kernel.ROOT).as_posix(), sha256(p.read_bytes()).hexdigest()) for p in files]])


def _compile(module, source, imports, expected):
    """Restore bytes from memory into a fresh private import directory, never from an archive."""
    with TemporaryDirectory(dir=kernel.ROOT/".lake") as tmp:
        work = Path(tmp).resolve()
        for name, blob in imports.items():
            (work/(name+".olean")).write_bytes(blob)
        inp, out = work/(module+".lean"), work/(module+".olean")
        inp.write_bytes(source.encode("utf8"))
        run = kernel.lake(kernel.ROOT, "env", "lean", "-R", str(work), "-o", str(out), str(inp),
                          module_dir=work)
        output = getattr(run, "stdout", None)
        status, axioms = kernel.audit_result(getattr(run, "returncode", None), output, expected)
        if status != "accepted" or not out.is_file():
            lines = output.splitlines() if type(output) is str else []
            log = "\n".join(line for line in lines if not line.startswith(kernel.MARKER))
            reason = "missing compiled module" if status == "accepted" else status
            raise Diagnostic("E_KERNEL", "/revision", "accepted Lean module", reason+" "+log[:1800])
        return out.read_bytes(), {expected[n]: deps for n, deps in axioms.items()}


def _body(text):
    # The static host includes imports and its own audits for the monolithic CLI.
    # Reissue those audits with fully qualified names after leaving each namespace.
    return "\n".join(line for line in text.split("\n")
                     if not line.startswith(("import ORProof.", "run_cmd ORProof.audit `")))


class Session:
    """Single-writer, process-local proof cache. No loading, pickle or JSON hydration."""

    def __init__(self, *, compare=False):
        self.compare = compare
        self._modules = {}
        self._cache = {}
        self._previous = {}
        self._env = None
        self.last = None
        self._revision = 0

    @property
    def revision(self):
        return self._revision

    def _stage(self, parts, names, version):
        if not kernel.valid_declarations(names):
            raise Diagnostic("E_KERNEL", "/graph", "distinct declarations", "invalid names")
        env = context(version)
        reset = env != self._env or len(self._modules) >= 32
        cache = {} if reset else self._cache
        imports = {} if reset else self._modules
        module = "BranchRevision"+uuid4().hex
        lines = ["import ORProof.BranchBound", "import ORProof.Mps"]
        if imports:
            lines.append("import "+next(reversed(imports)))
        ids, graph, expected, selected = {}, {}, {}, {}
        checked, reused = [], []
        for label, deps, text, decls in parts:
            body = _body(text)
            parents = {d: ids[d] for d in deps}
            key = identity("branch-declaration.v1", [env, label, parents, body, decls])
            ids[label] = key
            graph[label] = dict(key=key, parents=parents, declarations=decls)
            if key in cache:
                reused.append(label)
                selected[label] = cache[key]
                continue
            checked.append(label)
            ns = "Slice"+key
            lines.append("namespace "+ns)
            if label != "model":
                lines.append(HEADER)
            local = [d for d in deps if any(not n.startswith("ORProof.") for n in graph[d]["declarations"])]
            if local:
                lines.append("open "+" ".join("Slice"+ids[d] for d in local))
            lines += [body, "end "+ns]
            for n in decls:
                full = n if n.startswith("ORProof.") else ns+"."+n
                expected[full] = n
                lines.append("run_cmd ORProof.audit `"+full)
        ax = {}
        source = ""
        blob = None
        if checked:
            source = "\n".join(lines)+"\n"
            blob, ax = _compile(module, source, imports, expected)
            for label in checked:
                selected[label] = {n: ax[n] for n in graph[label]["declarations"]}
        combined = {n: deps for row in selected.values() for n, deps in row.items()}
        if (set(combined) != set(names) or len(names) != sum(map(len, selected.values()))
                or any(not kernel.APPROVED_AXIOMS.issuperset(deps) for deps in combined.values())):
            raise Diagnostic("E_KERNEL", "/graph", "all declarations exactly once", "inconsistent grouping")
        if context(version) != env:
            raise Diagnostic("E_KERNEL", "/environment", "unchanged proof environment", "changed during check")
        report = dict(revision=self._revision+1, environment=env, graph=graph, checked=checked, reused=reused,
                      removed=sorted(self._previous.keys()-ids.keys()),
                      changed=[n for n in ids if n in self._previous and ids[n] != self._previous[n]],
                      checked_declarations=len(expected), total_declarations=len(names),
                      compiled_bytes=len(source.encode()), cache_reset=reset, cold_match=None)

        def commit():
            self._modules = dict(imports)
            if blob is not None:
                self._modules[module] = blob
            self._cache = {**cache, **{ids[n]: selected[n] for n in checked}}
            self._previous = ids
            self._env = env
            self._revision += 1
            self.last = report

        # The caller may edit a returned receipt. Keep the cache detached.
        return deepcopy(combined), commit, report
