"""Lower a closed scalar CFG fragment to a universal Lean loop and a replayable goal graph."""
import re
import subprocess

from core.analysis.flow import value_view
from core.math import Diagnostic, fields, identity
from .kernel import ROOT, build, check_module, digest, lake
from .receipts import checked_result, index

RULE = "orproof.total-loop.v2"
_UNSAVED = object()


def _require(ok, path, expected, value):
    if not ok:
        raise Diagnostic("E_ENCODING", path, expected, str(value))


def _expr(term, env):
    """Only generated names and integer literals enter the Lean source."""
    _require(term.kind in ("Nat", "Int", "Bool"), term.path, "integer or boolean term", term.kind)
    if term.op == "literal":
        if type(term.value) is bool:
            return "True" if term.value else "False"
        return f"({term.value} : Int)"
    if term.op == "global":
        _require(term.value in env, term.path, "bound scalar", term.value)
        return env[term.value]
    symbols = {"+": "+", "-": "-", "*": "*", "==": "=", "<": "<", "<=": "≤", "and": "∧", "or": "∨"}
    _require(term.op in symbols, term.path, "total linear integer arithmetic", term.op)
    if term.op == "*":
        _require(any(x.op == "literal" for x in term.args), term.path, "constant multiplier", term.op)
    left, right = (_expr(x, env) for x in term.args)
    return f"({left} {symbols[term.op]} {right})"


def _and(terms):
    return " ∧ ".join(terms) or "True"


def _shape(program, task):
    c, m = task.contract, task.computation
    _require(c.scope == "family" and c.actions == "all" and c.stop == "solution" and c.steps is None,
             "/contract", "family, all actions, total solution without step budget", c.id)
    _require([g.kind for g in c.guarantees] == ["optimal"], "/contract/guarantees", "optimal", c.id)
    _require(m.stream is None and all(o.when == "start" for o in m.observations)
             and all(n is None for _, n in m.limits), "/analysis", "offline without budget", m.id)
    _require(len(c.problem.decisions) == 1 and c.problem.decisions[0].kind in ("Int", "Nat"),
             "/decisions", "one integer decision", c.problem.decisions)
    _require(c.problem.params and all(x.kind in ("Int", "Nat") for x in c.problem.params),
             "/params", "integer parameters", c.problem.params)
    main, *helpers = program.procedures
    view = value_view(main, helpers)
    inlined = {r["procedure"] for r in view.reductions if "procedure" in r}
    _require(inlined == {p.name for p in helpers}, "/procedures", "only total scalar helpers", sorted(inlined))
    proc = view.procedure
    blocks = proc.blocks
    heads = [i for i, b in enumerate(blocks) if b.op == "while"]
    _require(len(heads) == 1, "/body", "one loop", heads)
    i = heads[0]
    _require(i > 0 and proc.entry == 0, "/body", "scalar initialization", i)
    for pc, b in enumerate(blocks[:i]):
        _require(b.op in ("state", "let") and b.next == pc+1 and b.alternate == -1
                 and b.args[2] is None and b.args[1].kind in ("Nat", "Int"), b.path, "integer binding", b.op)
    body = blocks[i+1:-1]
    ops = [b.op for b in body]
    _require(ops in (["update"], ["choose", "update"]), blocks[i].path, "optional choice then update", ops)
    _require(blocks[i].next == i+1 and blocks[i].alternate == len(blocks)-1
             and blocks[-1].op == "return" and blocks[-1].next == blocks[-1].alternate == -1,
             blocks[i].path, "body and explicit exit", "unexpected control flow")
    for j, b in enumerate(body):
        _require(b.next == (i if j == len(body)-1 else i+2) and b.alternate == -1,
                 b.path, "one back edge, no fallback", b.next)
    return view, i


def _definitions(program, task):
    view, idx = _shape(program, task)
    proc = view.procedure
    problem = task.contract.problem
    head, body, exit_block = proc.blocks[idx], proc.blocks[idx+1:-1], proc.blocks[-1]
    guard, invariants, rank = head.args
    inputs = {d.name: f"p.i{j}" for j, d in enumerate(problem.params)}
    assumptions = [f"0 ≤ {inputs[d.name]}" for d in problem.params if d.kind == "Nat"]
    assumptions.extend(_expr(t, inputs) for t in problem.assumptions)
    init = inputs.copy()
    for b in proc.blocks[:idx]:
        slot, value, _ = b.args
        init[slot] = _expr(value, init)
    slots = {slot: f"s.v{i}" for i, (slot, _, _) in enumerate(proc.layout)}
    state = {**inputs, **slots}
    inv = ["validInput p"] + [f"0 ≤ {slots[name]}" for name, kind, _ in proc.layout if kind == "Nat"]
    inv.extend(_expr(t, state) for t in invariants)
    before = state.copy()
    allowed, size = "a = 0", 1
    if len(body) == 2:
        name, extent, eligible, score, fallback = body[0].args
        _require(not fallback and extent.op == "literal" and 1 <= extent.value <= 64, extent.path,
                 "constant choice size between 1 and 64 with no fallback", extent.op)
        size = extent.value
        before[name] = "a"
        allowed = f"0 ≤ a ∧ a < {size} ∧ {_expr(eligible, before)}"
        _expr(score, before)  # Validate totality. The theorem quantifies over every allowed choice.
    after = before.copy()
    for slot, index, value in body[-1].args:
        _require(index is None, body[-1].path, "scalar update", index)
        after[slot] = _expr(value, before)
    decision = problem.decisions[0]
    lo, hi = decision.domain
    output_env = {**inputs, decision.name: "x"}
    feasible = [f"({lo} : Int) ≤ x", f"x ≤ ({hi} : Int)"]
    feasible.extend(_expr(t, output_env) for t in problem.constraints)
    obj = _expr(problem.objective, output_env)
    better = "cost p x ≤ cost p y" if problem.direction == "minimize" else "cost p y ≤ cost p x"
    answer = _expr(exit_block.args[0][1], state)
    input_fields = "\n".join(f"  i{i} : Int" for i in range(len(inputs)))
    state_fields = "\n".join(f"  v{i} : Int" for i in range(len(slots)))
    initial = ", ".join(init[x] for x in slots)
    update = ", ".join(after[x] for x in slots)
    source = f"""import ORProof.Loop
import ORProof.Audit
open ORProof.Loop
set_option maxHeartbeats 1500000
structure Inputs where
{input_fields}
structure Store where
{state_fields}
def validInput (p : Inputs) : Prop := {_and(assumptions)}
def initial (p : Inputs) : Store := ⟨{initial}⟩
def invariant (p : Inputs) (s : Store) : Prop := {_and(inv)}
def rawRank (p : Inputs) (s : Store) : Int := {_expr(rank, state)}
def rank (p : Inputs) (s : Store) : Nat := (rawRank p s).toNat
def machine (p : Inputs) : Machine Store Int Int where
  safe := fun s => invariant p s ∧ 0 ≤ rawRank p s
  guard := fun s => {_expr(guard, state)}
  allowed := fun s a => {allowed}
  step := fun s a => ⟨{update}⟩
  answer := fun s => {answer}
def feasible (p : Inputs) (x : Int) : Prop := {_and(feasible)}
def cost (p : Inputs) (x : Int) : Int := {obj}
def post (p : Inputs) (x : Int) : Prop :=
  feasible p x ∧ ∀ y, feasible p y → {better}
"""
    return source, size, head, body, exit_block, view


def generate(program, task):
    subject = program.bind(task)
    source, size, head, body, exit_block, view = _definitions(program, task)
    arithmetic = "  simp only [machine, rank, rawRank, invariant, initial, validInput, feasible, cost] at * <;> omega"
    facts = "\n".join(f"  have h{i} : ¬ (machine p).allowed s {i} := fun ha => h ⟨{i}, ha⟩"
                      for i in range(size))
    progress = ("  intro s hs hg\n  exact ⟨0, rfl⟩" if len(body) == 1 else
                "  intro s hs hg\n  apply Classical.byContradiction\n  intro h\n" +
                facts + "\n  clear h\n" + arithmetic)
    goals = [
        ("initOK", "validInput p → invariant p (initial p)", "/body", "  intro hi\n" + arithmetic),
        ("safeOK", "∀ s, invariant p s → (machine p).safe s", head.path,
         "  intro s hs\n" + arithmetic),
        ("enabledOK", "∀ s, invariant p s → (machine p).guard s → ∃ a, (machine p).allowed s a",
         body[0].path, progress),
        ("preserveOK", "∀ s a, invariant p s → (machine p).guard s → (machine p).allowed s a → "
         "invariant p ((machine p).step s a)", body[-1].path, "  intro s a hs hg ha\n" + arithmetic),
        ("decreaseOK", "∀ s a, invariant p s → (machine p).guard s → (machine p).allowed s a → "
         "rank p ((machine p).step s a) < rank p s", head.path + "/3", "  intro s a hs hg ha\n" + arithmetic),
        ("exitOK", "∀ s, invariant p s → ¬(machine p).guard s → post p ((machine p).answer s)",
         exit_block.path, "  intro s hs hg\n  unfold post\n  constructor\n  ·\n" +
         "\n".join("  " + line for line in arithmetic.splitlines()) + "\n  · intro y hy\n" +
         "\n".join("  " + line for line in arithmetic.splitlines())),
        ("checkedLoop", "validInput p → Within (machine p) (post p) (rank p (initial p) + 1) (initial p)",
         "/body", """  intro hi
  have obligations : Obligations (machine p) (post p) (invariant p) (rank p) :=
    ⟨safeOK p, enabledOK p, preserveOK p, decreaseOK p, exitOK p⟩
  exact sound _ _ obligations _ (initOK p hi)"""),
    ]
    nodes = []
    for name, goal, path, proof in goals:
        line = source.count("\n") + 1
        source += f"theorem {name} (p : Inputs) : {goal} := by\n{proof}\n"
        nodes.append(dict(name=name, formula=goal, path=path, line=line,
                          dependencies=[x["name"] for x in nodes] if name == "checkedLoop" else []))
    names = [x["name"] for x in nodes]
    source += "".join(f"run_cmd ORProof.audit `{name}\n" for name in names)
    files = ("ORProof/Loop.lean", "ORProof/Audit.lean", "lean-toolchain", "lake-manifest.json",
             "lakefile.toml", "kernel.py", "loops.py", "receipts.py", "../core/program/lower.py",
             "../core/math/terms.py", "../core/problem/__init__.py", "../core/contracts/spec.py",
             "../core/analysis/flow.py")
    hashes = {f: digest((ROOT / f).read_text(encoding="utf8")) for f in files}
    scope = dict(rule=RULE, subject=subject.id, task=task.id, contract=task.contract.id, program=program.id,
                 problem=program.problem, domain="family", actions=task.contract.actions, trust=task.trust,
                 computation=task.computation.id, flow=view.record(),
                 target_sha256=digest(source), sources=hashes)
    for node in nodes:
        node["id"] = identity("loop-goal.v1", [scope, node["name"], node["formula"], node["dependencies"]])
    return dict(schema="orproof.loop-graph.v1", scope=scope, root="checkedLoop", nodes=nodes), source


def validate_graph(graph, expected):
    fields(graph, "/graph", ("schema", "scope", "root", "nodes"))
    nodes = graph["nodes"]
    if type(nodes) is not list or len(nodes) != len(expected["nodes"]):
        raise Diagnostic("E_COVERAGE", "/graph/nodes", len(expected["nodes"]), "different goal count")
    edges = {}
    for i, node in enumerate(nodes):
        path = f"/graph/nodes/{i}"
        fields(node, path, expected["nodes"][0].keys())
        name, deps = node["name"], node["dependencies"]
        if type(name) is not str or name in edges or type(deps) is not list or any(type(x) is not str for x in deps):
            raise Diagnostic("E_GRAPH", path, "unique goals and named dependencies", name)
        edges[name] = deps

    visited = set()

    def walk(key, ancestors):
        if key in visited:
            return
        if key in ancestors:
            raise Diagnostic("E_CYCLE", "/graph/nodes", "acyclic evidence", key)
        if key not in edges:
            raise Diagnostic("E_COVERAGE", "/graph/nodes", "available premise", key)
        for other in edges[key]:
            walk(other, ancestors | {key})
        visited.add(key)

    for name in edges:
        walk(name, set())
    if identity("loop-graph", graph) != identity("loop-graph", expected):
        raise Diagnostic("E_EVIDENCE", "/graph", "goal graph rebuilt from current host and program", "mismatch")


def verify(program, task, saved=_UNSAVED):
    return check_generated(*generate(program, task), "ORProof.Loop", saved)


def check_generated(graph, source, module, saved=_UNSAVED):
    """Only callers generating fresh trusted source may use this internal backend."""
    if saved is not _UNSAVED:
        validate_graph(saved, graph)
    report = _check(graph, source, module)
    report["receipt"] = index(report)
    return report


def _check(graph, source, module):
    names = [g["name"] for g in graph["nodes"]]
    report = dict(schema="orproof.loop-report.v1", graph=graph, target_source=source,
                  trust=dict(translation="trusted", proof="lean_kernel", implementation_refinement="open",
                             complexity="open", membership="open", selector="all_allowed_actions"))
    try:
        version = build(ROOT)
        built = lake(ROOT, "build", module)
        if built.returncode:
            raise RuntimeError(built.stdout)
        status, axioms, log = checked_result(check_module(ROOT, source, tuple(names)), names)
        if status == "unknown":
            return dict(report, status=status, reason="invalid_evidence", program_theorem="open")
    except subprocess.TimeoutExpired:
        return dict(report, status="unknown", reason="backend_timeout", program_theorem="open")
    except (OSError, RuntimeError) as exc:
        return dict(report, status="unknown", reason="backend_error", detail=str(exc), program_theorem="open")
    failed = []
    audit_line = source[:source.index("run_cmd")].count("\n") + 1
    for row in re.findall(r"Replay.lean:(\d+):\d+: error:", log):
        if int(row) >= audit_line:
            continue
        nearby = [n for n in graph["nodes"] if n["line"] <= int(row)]
        if nearby and nearby[-1]["name"] not in failed:
            failed.append(nearby[-1]["name"])
    accepted = status == "accepted"
    return dict(report, status="kernel_loop_checked" if accepted else status, toolchain=version, axioms=axioms,
                program_theorem="proved" if accepted else "open", diagnostic_goals=failed,
                log="" if accepted else log)
