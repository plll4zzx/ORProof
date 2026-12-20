"""Revision-local, positive-only caching of closed Lean implications."""
from copy import deepcopy

from core.dependencies import program_graph
from core.math import Diagnostic, identity
from core.program.implementation import interpreter
from formal import kernel
from formal.local_goals import Generator
from formal.obligations import _batch

HEADER = """import ORProof.Audit
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
"""
TACTIC = "by (try dsimp only at *) <;> (first | omega | simp only [false_or, false_implies])"


def environment(version):
    files = ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "ORProof/Audit.lean",
             "kernel.py", "local_proofs.py", "local_goals.py", "obligations.py", "loops.py",
             "revision.py", "analysis.py", "vector_task.py", "../core/revision.py",
             "../core/dependencies.py", "../core/synthesis/patches.py", "../frontends/task.py",
             "../frontends/program_text.py")
    return dict(toolchain=version, runtime=interpreter()["id"], sources={
        name:kernel.digest((kernel.ROOT/name).read_text(encoding="utf8")) for name in files})


class LocalSession:
    def __init__(self, cold=False, work=None):
        self.cache = None if cold else {}
        self.work = work

    def check(self, current, env):
        graph = program_graph(current)
        scope = identity("local-context.v1", [graph["scope"], env, HEADER, TACTIC])
        report = dict(schema="orproof.local-lemmas.v1", scope=scope, environment=env,
                      subject=current.revision.program.bind(current.analysis).id,
                      revision=current.id, goals=[], coverage="open", family="open",
                      translation="typed_cfg_trusted", runtime="open")
        try:
            nodes = Generator(current, graph).generate()
        except Diagnostic as exc:
            if exc.code not in ("E_ENCODING", "E_BUDGET"):
                raise
            return dict(report, status="unsupported", diagnostic=exc.record())
        if not nodes:
            return dict(report, status="no_local_goals")
        pending, accepted = {}, {}
        for node in nodes:
            key = identity("local-implication.v1", [scope, node["site"], node["uses"], node["proposition"]])
            name = "localGoal"+key
            if name in accepted or name in pending:
                raise Diagnostic("E_CONFLICT", node["path"], "unique local goal", name)
            node.update(key=key, theorem=name)
            if self.cache is not None and key in self.cache:
                accepted[name] = deepcopy(self.cache[key])
            else:
                pending[name] = f"theorem {name} {node['proposition']} := {TACTIC}\n"
        attempts = []
        if pending:
            # On tactic failure, _batch rechecks the independent leaves in a
            # clean module. Never retain declarations from a failed invocation.
            accepted.update(_batch(HEADER, pending, attempts, {}))
        for node in nodes:
            name, key = node["theorem"], node["key"]
            if name in accepted:
                node.update(status="proved", axioms=accepted[name])
                if self.cache is not None:
                    self.cache[key] = deepcopy(accepted[name])
            else:
                node.update(status="open", reason="unproved_implication")
        if self.work is not None:
            self.work.append(dict(revision=current.id, cold=self.cache is None,
                                  reused=[n["site"] for n in nodes if n["theorem"] not in pending],
                                  rechecked=[n["site"] for n in nodes if n["theorem"] in pending],
                                  modules=attempts))
        return dict(report, status="local_only" if len(accepted)==len(nodes) else "open",
                    goals=nodes, proved=len(accepted), pending=len(nodes)-len(accepted))
