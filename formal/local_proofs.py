"""Revision-local, positive-only caching of closed Lean implications."""
from copy import deepcopy

from core.dependencies import program_graph
from core.math import Diagnostic, identity
from core.program.implementation import interpreter
from formal import cutpoints, kernel, frontier
from formal.local_goals import Generator
from formal.obligations import _batch

HEADER = """import ORProof.Audit
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000

private theorem strideBounds (i n w : Int) (hi : 0 ≤ i) (hw : 0 ≤ w) (h : i < n) :
    0 ≤ i*w ∧ i*w + w ≤ n*w ∧ (i + 1 < n → i*w + w + w ≤ n*w) := by
  refine ⟨Int.mul_nonneg hi hw, ?_, ?_⟩
  · have h1 := Int.mul_le_mul_of_nonneg_right (show i + 1 ≤ n by omega) hw
    simpa only [Int.add_mul, Int.one_mul] using h1
  · intro h2
    have h3 := Int.mul_le_mul_of_nonneg_right (show i + 1 + 1 ≤ n by omega) hw
    simpa only [Int.add_mul, Int.one_mul] using h3
"""
TACTIC = ("by (try dsimp only at *) <;> (first | omega | "
          "(repeat' apply And.intro) <;> intros <;> omega | simp only [false_or, not_true_eq_false, false_implies])")


def tactic(node):
    if not node["strides"]:
        return TACTIC
    steps = [f"  try have rowBound{k} := strideBounds {i} {n} {w} (by omega) (by omega) (by omega)"
             for k, (i, n, w) in enumerate(node["strides"])]
    return "by\n"+"\n".join(steps)+"\n  "+TACTIC[3:]


def range_tactic(node, hints):
    if hints["selector"]:
        return "by apply ORProof.LocalRange.select"
    lines = ["by", "  try dsimp only at *", "  try omega"]

    def specialize(indent, name):
        for h in hints["limits"][:12]:
            lines.append(f"{indent}try have bound{h}{name} := ORProof.LocalRange.atIndex {h} {name} (by assumption)")

    for name in hints["indices"][-4:]:
        specialize("  ", name)
    if node["kind"] == "progress_or_fallback":
        for h in hints["witnesses"][:8]:
            lines.extend(["  try", f"    obtain ⟨j, hj, hp⟩ := ORProof.LocalRange.witness {h} (by omega)",
                          "    exact ⟨j,hj,by omega⟩"])
        lines.append("  try exact ⟨0,by omega,by first | trivial | omega⟩")
    lines.extend(["  repeat' apply And.intro", "  all_goals",
                  "    try apply (ORProof.LocalRange.upper ..).mpr; constructor",
                  "    all_goals try apply ORProof.LocalRange.sumBound _ _ (by omega)",
                  "    all_goals try", "      intro ix hx"])
    specialize("      ", "ix")
    lines.extend(["      intros", "      repeat' split", "      all_goals omega", "    all_goals",
                  "      try simp (disch := omega) only [ORProof.LocalRange.sumWrite, "
                  "ORProof.LocalRange.sumZero, Int.toNat_ofNat, Int.toNat_of_nonneg, if_neg]",
                  "      all_goals intros; omega"])
    return "\n".join(lines)


def environment(version):
    files = ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "ORProof/Audit.lean",
             "kernel.py", "local_proofs.py", "local_goals.py", "obligations.py", "loops.py", "receipts.py",
             "revision.py", "analysis.py", "vector_task.py", "../core/revision.py",
             "../core/dependencies.py", "../core/synthesis/patches.py", "../frontends/task.py",
             "../frontends/program_text.py")
    return dict(toolchain=version, runtime=interpreter()["id"], sources={
        name:kernel.digest((kernel.ROOT/name).read_text(encoding="utf8")) for name in files})


class LocalSession:
    def __init__(self, cold=False, work=None, *, array_facts=False):
        self.cache = None if cold else {}
        self.cut_cache = None if cold else {}
        self.work = work
        self.array_facts = array_facts

    def check(self, current, env):
        graph = program_graph(current)
        search = any(b.op=="frontier" for p in current.revision.program.procedures for b in p.blocks)
        if self.array_facts:
            if search or kernel.transport.get() is not None:
                raise Diagnostic("E_CAPABILITY", "/local", "direct local array proof", "unsupported backend")
            from formal import array_facts
            trial = array_facts.ArrayGenerator(current, graph)
            extra = {f:kernel.digest((kernel.ROOT/f).read_text(encoding="utf8"))
                     for f in ("array_facts.py", "ORProof/GridFacts.lean")}
            attempts = []
            proposed = self._check(current, dict(env, array_facts=extra), graph, trial, attempts,
                                   grid=array_facts)
            record = dict(sources=extra, candidates=trial.facts, scope=proposed["scope"])
            if trial.facts and proposed["status"] == "local_only":
                if self.work is not None:
                    self.work.extend(attempts)
                return dict(proposed, array_facts=dict(record, status="proved"))
            # A proof under a failed induction hypothesis must not discharge
            # even a single ordinary leaf. Retry from the original invariants.
            record["status"] = "rejected" if trial.facts else "no_match"
            record["failed"] = [n["site"] for n in proposed["goals"] if n["status"] != "proved"]
            if "diagnostic" in proposed:
                record.update(status="unsupported", diagnostic=proposed["diagnostic"])
            ordinary = self._check(current, env, graph, Generator(current, graph), self.work)
            if self.work is not None and ordinary["goals"] and attempts:
                self.work[-1]["discarded"] = attempts[0]
            return dict(ordinary, array_facts=record)
        if search:
            env = deepcopy(env)
            env["frontier"] = {n:kernel.digest((kernel.ROOT/n).read_text(encoding="utf8"))
                               for n in frontier.SOURCES}
        return self._check(current, env, graph, Generator(current, graph), self.work)

    def _check(self, current, env, graph, generator, work, *, grid=None):
        scope = identity("local-context.v1", [graph["scope"], env, HEADER, TACTIC])
        report = dict(schema="orproof.local-lemmas.v1", scope=scope, environment=env,
                      subject=current.revision.program.bind(current.analysis).id,
                      revision=current.id, goals=[], coverage="open", family="open",
                      translation="typed_cfg_trusted", runtime="open")
        try:
            nodes = generator.generate()
        except Diagnostic as exc:
            if exc.code not in ("E_ENCODING", "E_BUDGET"):
                raise
            return dict(report, status="unsupported", diagnostic=exc.record())
        if not nodes:
            return dict(report, status="no_local_goals")
        header = HEADER
        if grid:
            if not generator.facts:
                return dict(report, status="no_match")
            header = "import ORProof.GridFacts\n"+header
        if generator.range_hints:
            header = "import ORProof.LocalRange\n"+header
            env = deepcopy(env)
            env["ranges"] = {n:kernel.digest((kernel.ROOT/"ORProof"/(n+".lean")).read_text(encoding="utf8"))
                             for n in ("LocalRange","PrefixComparison","VectorFold","FamilyCost")}
        if header != HEADER:
            scope = identity("local-context.v1", [graph["scope"], env, header, TACTIC])
            report.update(environment=env, scope=scope)
        pending, accepted = {}, {}
        for node in nodes:
            hints = generator.range_hints.get(node["site"])
            if grid and node["site"] in generator.reads:
                proof = grid.tactic(node, generator.reads[node["site"]])
            else:
                proof = range_tactic(node, hints) if hints else tactic(node)
            key = identity("local-implication.v2", [scope, node["site"], node["uses"], node["proposition"], proof])
            name = "localGoal"+key
            if name in accepted or name in pending:
                raise Diagnostic("E_CONFLICT", node["path"], "unique local goal", name)
            node.update(key=key, theorem=name)
            if self.cache is not None and key in self.cache:
                accepted[name] = deepcopy(self.cache[key])
            else:
                pending[name] = f"theorem {name} {node['proposition']} := {proof}\n"
        attempts = []
        if generator.region_rules:
            report["frontier"] = frontier.audit(generator, attempts)
        if pending:
            # On tactic failure, _batch rechecks the independent leaves in a
            # clean module. Never retain declarations from a failed invocation.
            if generator.range_hints:
                kernel.lake(kernel.ROOT, "build", "ORProof.LocalRange").check_returncode()
            if grid:
                kernel.lake(kernel.ROOT, "build", "ORProof.GridFacts").check_returncode()
            accepted.update(_batch(header, pending, attempts, {}))
        for node in nodes:
            name, key = node["theorem"], node["key"]
            if name in accepted:
                node.update(status="proved", axioms=accepted[name])
                if self.cache is not None and (not grid or len(accepted)==len(nodes)):
                    self.cache[key] = deepcopy(accepted[name])
            else:
                node.update(status="open", reason="unproved_implication")
        report.update(status="local_only" if len(accepted)==len(nodes) else "open",
                      goals=nodes, proved=len(accepted), pending=len(nodes)-len(accepted))
        if not grid:
            cutpoints.strengthen(current, generator, report, attempts, self.cut_cache)
        if work is not None:
            work.append(dict(revision=current.id, cold=self.cache is None,
                             reused=[n["site"] for n in nodes if n.get("without_cut", n)["theorem"] not in pending],
                             rechecked=[n["site"] for n in nodes if n.get("without_cut", n)["theorem"] in pending],
                             modules=attempts))
        return report
