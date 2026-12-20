"""In-process replay of host-constructed theorem instances with selective proof reuse."""
from copy import deepcopy
import subprocess

from core.derivation import Derivation
from core.math import Diagnostic, SEMANTICS, identity
from .kernel import ROOT, build, check_module, digest, valid_declarations
from .receipts import checked_result, valid_audit

COMMON = ("formal/ORProof/Audit.lean", "formal/lean-toolchain", "formal/lakefile.toml",
          "formal/lake-manifest.json", "formal/kernel.py", "formal/instances.py", "formal/receipts.py",
          "core/math/data.py", "core/derivation.py", "core/knowledge.py")


def hashes(paths):
    return {name: digest((ROOT.parent / name).read_text(encoding="utf8")) for name in paths}


class Batch:
    """Only trusted adapters construct batches. Neither graphs nor modules come from saved receipts."""
    def __init__(self, catalog, previous, checks):
        self.graph = Derivation()
        for ref in sorted(catalog.entries):
            self.graph.entry(catalog, ref)
        self.catalog = catalog
        self.previous = previous
        self.accepted = {}
        self.checks = checks
        self.work = dict(checked=[], reused=[], blocked=[], deferred=[])
        try:
            self.environment = dict(toolchain=build(ROOT), sources=hashes(COMMON),
                                    semantics=SEMANTICS, policy="lean_kernel_audit.v1")
        except subprocess.TimeoutExpired:
            self.environment = dict(unavailable="backend_timeout")
        except (OSError, RuntimeError, UnicodeError):
            self.environment = dict(unavailable="backend_unavailable")

    def application(self, name, claim, binding, parents, code, files):
        """Generate the exact proposition again before any lookup in the live cache."""
        graph = self.graph
        parents = tuple(parents)
        blockers = [p for p in parents if graph.nodes[p]["status"] not in ("available", "proved")]
        spec = dict(claim=claim, binding=binding, environment=identity("backend", self.environment))

        def finish(status, work, **details):
            self.work[work].append(name)
            return graph.add(name, "application", spec, status, parents, **details)

        if blockers:
            status = "unknown" if all(graph.nodes[p]["status"] == "unknown" for p in blockers) else "blocked"
            return finish(status, "blocked", blockers=blockers)
        if "unavailable" in self.environment:
            return finish("unknown", "deferred", reason=self.environment["unavailable"])
        try:
            spec["sources"] = hashes(files)
            source, declarations = code()
        except (OSError, UnicodeError):
            return finish("unknown", "deferred", reason="source_unavailable")
        except Diagnostic as exc:
            if exc.code != "E_BUDGET":
                raise
            return finish("unknown", "deferred", diagnostic=exc.record())
        if not isinstance(declarations, (tuple, list)) or not valid_declarations(declarations):
            return finish("unknown", "deferred", reason="invalid_declarations")
        root = declarations[-1]
        start = source.index(f"theorem {root}\n" if f"theorem {root}\n" in source else f"theorem {root} ")
        spec.update(target_sha256=digest(source), declarations=list(declarations),
                    expected_type=source[start:source.index(" := ", start)])
        key = graph.key("application", spec, parents)
        prior = self.accepted.get(key) or self.previous.get(key)
        if prior is not None:
            if (prior.get("key") != key or prior.get("target_source") != source
                    or not valid_audit(declarations, prior.get("axioms"))):
                return finish("unknown", "deferred", reason="invalid_evidence")
            self.accepted[key] = prior
            return finish("proved", "reused", proof=deepcopy(prior))
        if len(self.work["checked"]) >= self.checks:
            return finish("unknown", "deferred", reason="check_budget")
        try:
            result = check_module(ROOT, source, tuple(declarations))
        except subprocess.TimeoutExpired:
            return finish("unknown", "checked", reason="backend_timeout")
        except (OSError, RuntimeError):
            return finish("unknown", "checked", reason="backend_error")
        status, axioms, log = checked_result(result, declarations)
        if status == "unknown":
            return finish("unknown", "checked", reason="invalid_evidence")
        if status != "accepted":
            return finish("open" if status == "open" else "unknown", "checked", reason=status, log=log)
        receipt = dict(axioms=axioms, target_source=source, encoding="trusted", key=key)
        self.accepted[key] = deepcopy(receipt)
        return finish("proved", "checked", proof=receipt)


class Session:
    """The cache is private and scoped to consecutive revisions in this process."""
    def __init__(self):
        self._previous = Derivation()
        self._accepted = {}

    def check(self, catalog, construct, *, checks=64, cold=False):
        if type(checks) is not int or not 0 <= checks <= 1024:
            raise Diagnostic("E_BUDGET", "/checks", "0..1024", checks)
        # Host revocations survive a rejected draft. Do not publish the draft's
        # graph or newly checked applications until the revision is complete.
        roots = {"entry/" + ref for ref in catalog.withdrawn}
        old = self._previous
        for name in old.impact(roots):
            if old.nodes[name]["kind"] == "application":
                self._accepted.pop(old.nodes[name]["key"], None)
        batch = Batch(catalog, {} if cold else self._accepted, checks)
        construct(batch)
        graph = batch.graph
        if not graph.goals:
            raise Diagnostic("E_COVERAGE", "/goals", "at least one goal", [])
        change = graph.changes(old)
        roots.update(n for n in change["removed"] if old.nodes[n]["kind"] in ("declaration", "premise"))
        roots.update(n for n in change["changed"] if graph.nodes[n]["kind"] in ("declaration", "premise"))
        roots = sorted(roots)
        report = dict(schema="orproof.proof-revision.v1",
                      status="proved" if all(g["status"] == "proved" for g in graph.goals.values()) else "incomplete",
                      nodes=graph.nodes, goals=graph.goals, changes=change, environment=batch.environment,
                      withdrawn=sorted(catalog.withdrawn), work=batch.work, check_budget=checks,
                      impact=dict(roots=roots, before=old.impact(roots), after=graph.impact(roots)))
        # Keep only still active receipts. Failed updates do not alter the last revision.
        self._previous = deepcopy(graph)
        self._accepted = batch.accepted
        return report
