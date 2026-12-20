"""Lower indexed choice loops with parallel writes to Lean obligations."""
from dataclasses import dataclass
from pathlib import Path
import re

from core.math import Diagnostic, Vector, identity
from .kernel import ROOT, digest
from .loops import check_generated, _UNSAVED

RULE = "orproof.vector-choice.v2"


def require(ok, path, expected, value):
    if not ok:
        raise Diagnostic("E_ENCODING", path, expected, str(value))


def conj(xs):
    return " ∧ ".join(dict.fromkeys(xs)) or "True"


def cast(value):
    return f"({value} : Int)"


def numerator(arg, value):
    """All rational coordinates share an arbitrary positive denominator."""
    if arg.kind == "Rat":
        return value
    if arg.op == "literal" and arg.value == 0:
        return "(0 : Int)"
    return f"({cast(value)} * (p.scale : Int))"


class Encoder:
    """Binder extents justify direct reads. All other reads generate bounds goals."""

    def __init__(self, symbols, action_size=None):
        self.symbols = symbols
        self.action_size = action_size
        self.checks = []

    def size(self, value):
        return str(value) if type(value) is int else self.symbols[value]

    def index(self, i, extent, scope):
        if (i, extent) in scope or (i == "a" and extent == self.action_size):
            return
        prefix = "".join(f"∀ {k} : Nat, {k} < {n} → " for k, n in reversed(scope))
        self.checks.append(f"({prefix}{i} < {extent})")

    def expr(self, t, scope=()):
        op, args = t.op, t.args
        if op == "global":
            require(t.value in self.symbols, t.path, "live variable", t.value)
            return self.symbols[t.value]
        if op == "local":
            return scope[t.value][0]
        if op == "literal":
            if type(t.value) is bool:
                return "True" if t.value else "False"
            if t.kind == "Rat":
                require(t.value == 0, t.path, "zero rational literal", t.value)
                return "(0 : Int)"
            require(type(t.value) is int, t.path, "integer constant", t.value)
            return f"({t.value} : {t.kind})"
        if op == "at":
            v, i = args
            require(i.kind == "Nat", i.path, "natural index", i.kind)
            x = self.expr(i, scope)
            self.index(x, self.size(v.kind.size), scope)
            return f"({self.expr(v, scope)} {x})"
        if op == "sum":
            n = self.expr(args[0], scope)
            k = f"j{len(scope)}"
            body = self.expr(args[1], ((k, n), *scope))
            fold = "sumN" if t.kind == "Nat" else "sumI"
            return f"({fold} {n} (fun {k} => {body}))"
        if op in ("<", "<=") and args[0 if op == "<=" else 1].op == "maximum":
            # With empty value zero and a natural threshold, these comparisons
            # reduce exactly to a universal or existential bounded predicate.
            upper = op == "<="
            fold, threshold = args if upper else reversed(args)
            length, term, empty = fold.args
            require(empty.op == "literal" and empty.value == 0 and threshold.kind == "Nat",
                    t.path, "maximum with empty value 0 and natural threshold", t.key())
            n = self.expr(length, scope)
            k = f"j{len(scope)}"
            value = self.expr(term, ((k, n), *scope))
            bound = self.expr(threshold, scope)
            if term.kind == "Int":
                bound = cast(bound)
            if term.kind == "Rat":
                bound = numerator(threshold, bound)
            if upper:
                return f"(∀ {k} : Nat, {k} < {n} → {value} ≤ {bound})"
            return f"(∃ {k} : Nat, {k} < {n} ∧ {bound} < {value})"
        signs = {"<": "<", "<=": "≤", "==": "=", "and": "∧", "or": "∨",
                 "+": "+", "-": "-", "*": "*"}
        require(op in signs or op in ("min", "max"), t.path, "total arithmetic or comparison", op)
        x, y = (self.expr(arg, scope) for arg in args)
        if any(a.kind == "Rat" for a in args):
            if op == "*":
                require(not all(a.kind == "Rat" for a in args), t.path, "one integral factor", op)
                x, y = (cast(v) if a.kind == "Nat" else v for a, v in zip(args, (x, y)))
            else:
                x, y = (numerator(a, v) for a, v in zip(args, (x, y)))
        elif t.kind == "Int" or any(a.kind == "Int" for a in args):
            x, y = (cast(v) if a.kind == "Nat" else v for a, v in zip(args, (x, y)))
        if op in ("min", "max"):
            return f"({op} {x} {y})"
        return f"({x} {signs[op]} {y})"


@dataclass(frozen=True)
class Loop:
    vectors: tuple
    action: object
    head: object
    choice: object
    body: tuple
    exit: object
    result: str


def _shape(program, task):
    c, m = task.contract, task.computation
    p = c.problem
    require(c.scope == "family" and c.actions == "all" and c.stop == "solution" and c.steps is None
            and task.trust == "lean" and task.algorithm_class.membership == "total",
            "/contract", "total family, all actions, Lean", c.id)
    require(not m.stream and not m.oracles and all(v is None for _, v in m.limits)
            and all(o.when == "start" and o.granularity == "whole" for o in m.observations),
            "/analysis", "offline, whole input, no budgets", m.id)
    require(len(c.guarantees) == 1 and task.guarantee.kind in ("optimal", "ratio")
            and (task.guarantee.kind == "optimal" or task.guarantee.reference == "optimum")
            and p.direction == "minimize" and p.objective.kind in ("Nat", "Rat"),
            "/contract/guarantees", "natural or rational minimum relative to optimum", c.id)
    require(len(p.decisions) == 1 and isinstance(p.decisions[0].kind, Vector)
            and p.decisions[0].kind.element == "Nat", "/decisions", "one natural vector", p.id)
    require(p.params and all(x.kind == "Nat" or isinstance(x.kind, Vector)
            and x.kind.element in ("Nat", "Rat") for x in p.params),
            "/params", "natural scalars and natural or rational vectors", p.id)
    main = program.procedures[0]
    require(len(program.procedures) == 1 and not main.params and not main.requires
            and not main.ensures and main.decreases is None, "/body", "single main procedure", program.id)
    # Follow control flow, including both loop edges. A skipped binding can only
    # read total scalar input arithmetic. Its slot stays out of all environments,
    # so any later use is rejected by Encoder.expr.
    seen = set()
    def take(pc, expected, *, skip=True):
        while True:
            require(0 <= pc < len(main.blocks) and pc not in seen, "/body", expected, pc)
            seen.add(pc)
            block = main.blocks[pc]
            if block.op != "let" or not skip:
                require(block.op in expected, block.path, expected, block.op)
                return block
            _, expr, size = block.args
            require(size is None and expr.kind in ("Nat", "Int"), block.path, "scalar let", expr.kind)
            check = Encoder({d.name: f"p.i{i}" for i, d in enumerate(p.params)})
            check.expr(expr)
            require(not check.checks, block.path, "total expression", check.checks)
            pc = block.next

    layout = {slot: kind for slot, kind, _ in main.layout}
    vectors = []
    pc = main.entry
    while True:
        state = take(pc, ("state",))
        slot, value, size = state.args
        kind = layout[slot]
        pc = state.next
        if not isinstance(kind, Vector):
            require(kind == "Nat" and size is None and vectors, state.path, "natural action slot", slot)
            break
        require(kind.element in ("Nat", "Rat") and (size is None or size.op in ("global", "literal")),
                state.path, "input vector or fill of fixed input length", slot)
        vectors.append((state, kind))
    head = take(pc, ("while",))
    choice = take(head.next, ("choose",))
    require(choice.args[0] == slot and not choice.args[-1], choice.path, "action without fallback", slot)
    body = []
    pc = choice.next
    while pc >= 0 and main.blocks[pc] is not head:
        block = take(pc, ("let", "update", "if"), skip=False)
        condition = None
        if block.op == "if":
            condition, = block.args
            branch = take(block.next, ("update",), skip=False)
            require(branch.next == block.alternate, block.path, "one guarded update", block.alternate)
            block = branch
        body.append((condition, block))
        pc = block.next
    exit_ = take(head.alternate, ("return",))
    require(pc >= 0 and any(b.op == "update" for _, b in body) and exit_.next == -1
            and len(seen) == len(main.blocks), "/body", "single loop back edge and exit", program.id)
    output, = exit_.args
    decision = p.decisions[0]
    require(output[0] == decision.name and output[1].op == "global"
            and any(b.args[0] == output[1].value and k == decision.kind for b, k in vectors),
            exit_.path, "return a state vector", output[0])
    return Loop(tuple(vectors), state, head, choice, tuple(body), exit_, output[1].value)


def _type(kind):
    if isinstance(kind, Vector):
        return "Vec" if kind.element == "Nat" else "Nat → Int"
    return "Nat"


def _pack(values):
    return values[0] if len(values) == 1 else "⟨" + ", ".join(values) + "⟩"


def _step(loop, encoder, kinds):
    """Symbolically execute a single transition. One update has one pre-state."""
    for condition, block in loop.body:
        if block.op == "let":
            name, term, size = block.args
            require(size is None and term.kind in ("Nat", "Int", "Rat"), block.path, "scalar let", name)
            encoder.symbols[name] = encoder.expr(term)
            require(len(encoder.symbols[name]) <= 100000, block.path, "bounded expanded let", name)
            continue
        guard = encoder.expr(condition) if condition is not None else None
        writes, positions = {}, {}
        for target, index, rhs in block.args:
            require(target in kinds and index is not None and index.kind == "Nat",
                    block.path, "indexed vector write", target)
            kind = kinds[target]
            require(rhs.kind == kind.element, block.path, kind.element, rhs.kind)
            i = encoder.expr(index)
            encoder.index(i, encoder.size(kind.size), ())
            previous = positions.setdefault(target, [])
            encoder.checks.extend(f"({old} ≠ {i})" for old in previous)
            previous.append(i)
            put = "put" if kind.element == "Nat" else "putI"
            prior = writes.get(target, encoder.symbols[target])
            writes[target] = f"({put} {prior} {i} {encoder.expr(rhs)})"
        for target, updated in writes.items():
            if guard:
                updated = f"(if {guard} then {updated} else {encoder.symbols[target]})"
            require(len(updated) <= 100000, block.path, "bounded expanded transition", target)
            encoder.symbols[target] = updated
    return _pack([encoder.symbols[k] for k in kinds])


def definitions(program, task):
    program.bind(task)
    return _definitions(task, _shape(program, task))


def _definitions(task, loop):
    model = task.contract.problem
    decision = model.decisions[0]
    guard, invariants, rank = loop.head.args
    slot, extent, eligible, score, _ = loop.choice.args
    names = {d.name: f"p.i{i}" for i, d in enumerate(model.params)}
    inputs = Encoder(names)
    fields = "\n".join(f"  i{i} : {_type(d.kind)}" for i, d in enumerate(model.params))
    length = inputs.size(decision.kind.size)
    assumptions = [inputs.expr(t) for t in model.assumptions]
    require(not inputs.checks, "/assumptions", "statically in-range input reads", inputs.checks)
    kinds = {b.args[0]: kind for b, kind in loop.vectors}
    rational = any(isinstance(k, Vector) and k.element == "Rat"
                   for k in [*(d.kind for d in model.params), *kinds.values()])
    if rational:
        fields += "\n  scale : Nat"
        assumptions.insert(0, "0 < p.scale")
    domain = conj(assumptions)
    values = []
    for block, kind in loop.vectors:
        name, term, size = block.args
        value = inputs.expr(term)
        values.append(f"(fun _ => {value})" if size else value)
    initial = _pack(values)
    inputs.expr(loop.action.args[1])
    state_type = "abbrev State := Vec"
    symbols = {loop.result: "s"}
    answer = "id"
    if len(kinds) > 1:
        state_type = "structure State where\n" + "\n".join(
            f"  v{i} : {_type(k)}" for i, k in enumerate(kinds.values()))
        symbols = {name: f"s.v{i}" for i, name in enumerate(kinds)}
        answer = "fun s => " + symbols[loop.result]
    semantics = Encoder({**names, decision.name: "x"})
    lo, hi = decision.domain
    feasible = conj([f"(∀ i : Nat, i < {length} → {lo} ≤ x i ∧ x i ≤ {hi})",
                     *(semantics.expr(t) for t in model.constraints)])
    cost = semantics.expr(model.objective)
    factor = task.guarantee.amount if task.guarantee.kind == "ratio" else 1
    # The contract requires nonnegative costs at every feasible comparison
    # point even when the requested ratio is one. Nat supplies this by type.
    nonnegative = ("0 ≤ cost p y ∧ " if task.guarantee.kind == "ratio"
                   and model.objective.kind == "Rat" else "")
    head = Encoder({**names, **symbols})
    invariant = [head.expr(t) for t in invariants]
    raw = head.expr(rank)
    test = head.expr(guard)
    extent = head.expr(extent)
    body = Encoder({**head.symbols, slot: "a"}, extent)
    allowed = body.expr(eligible)
    body.expr(score)  # Universal choice erases only the ordering, never partial reads.
    step = _step(loop, body, kinds)
    safety = conj([*invariant, "0 ≤ rawRank p s", *head.checks,
                   f"(∀ a : Nat, a < {extent} → {conj(body.checks)})"])
    return f"""import ORProof.Indexed
import ORProof.Audit
open ORProof.Indexed ORProof.Loop
namespace VectorGoal
def sumI : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => sumI n f + f n
def putI (v : Nat → Int) (i : Nat) (x : Int) : Nat → Int := fun j => if j = i then x else v j
{state_type}
structure Inputs where
{fields}
def validInput (p : Inputs) : Prop := {domain}
def dataSafe (p : Inputs) : Prop := ({conj(inputs.checks)}) ∧ (∀ x : Vec, {conj(semantics.checks)})
def initial (p : Inputs) : State := {initial}
def cost (p : Inputs) (x : Vec) : {'Int' if model.objective.kind == 'Rat' else 'Nat'} := {cost}
def feasible (p : Inputs) (x : Vec) : Prop := {feasible}
def post (p : Inputs) (x : Vec) : Prop :=
  feasible p x ∧ ∀ y, feasible p y → {nonnegative}{factor.denominator} * cost p x ≤ {factor.numerator} * cost p y
def rawRank (p : Inputs) (s : State) : Int := {raw}
def rank (p : Inputs) (s : State) := (rawRank p s).toNat
def machine (p : Inputs) : Machine State Nat Vec where
  safe := fun s => {safety}
  guard := fun s => {test}
  allowed := fun s a => a < {extent} ∧ {allowed}
  step := fun s a => {step}
  answer := {answer}
structure Evidence (p : Inputs) where
  data : dataSafe p
  inv : State → Prop
  start : inv (initial p)
  rules : Obligations (machine p) (post p) inv (rank p)
end VectorGoal
"""


def _library(paths):
    # These are host-selected source modules, never paths read from saved evidence.
    # Like any Lean build, this assumes the local library code is safe to execute.
    base = (ROOT.parent/"library").resolve()
    bodies, hashes, locations = [], {}, []
    for item in paths:
        path = Path(item).resolve()
        if path.suffix != ".lean" or base not in path.parents:
            raise Diagnostic("E_PERMISSION", "/library", "reviewed library Lean source", str(path))
        text = path.read_text(encoding="utf8")
        key = path.relative_to(base).as_posix()
        require(key not in hashes, "/library", "distinct library sources", key)
        hashes[key] = digest(text)
        lines = []
        for number, line in enumerate(text.splitlines(), 1):
            if line in ("import ORProof.Indexed", "import ORProof.Audit"):
                continue
            if re.fullmatch(r"run_cmd ORProof.audit `[\w.]+", line):
                continue  # Audit the transitive closure from the generated goals.
            lines.append(line)
            locations.append((key, number))
        require(lines, "/library", "proof declarations", key)
        bodies.append("\n".join(lines))
    require(bodies, "/library", "reviewed proof of VectorGoal.Evidence", "missing")
    return "\n".join(bodies)+"\n", hashes, locations


def generate(program, task, paths):
    subject = program.bind(task)
    blocks = _shape(program, task)
    source = _definitions(task, blocks)
    library, hashes, locations = _library(paths)
    offset = source.count("\n")+1
    source += library + """
def boundEvidence (p : VectorGoal.Inputs) (h : VectorGoal.validInput p) :
    VectorGoal.Evidence p := vectorEvidence p h
"""
    head, choice, exit_ = blocks.head, blocks.choice, blocks.exit
    update = next(b for _, b in blocks.body if b.op == "update")
    inv = "(boundEvidence p h).inv"
    nodes = []

    def add(name, formula, path, body, deps=()):
        nonlocal source
        nodes.append(dict(name=name, formula=formula, path=path, line=source.count("\n")+1,
                          dependencies=list(deps)))
        source += f"theorem {name} (p : VectorGoal.Inputs) (h : VectorGoal.validInput p) : {formula} := by\n  {body}\n"

    add("vectorData", "VectorGoal.dataSafe p", "/problem", "exact (boundEvidence p h).data")
    add("vectorInit", f"{inv} (VectorGoal.initial p)", "/body", "exact (boundEvidence p h).start")
    add("vectorSafe", f"∀ s, {inv} s → (VectorGoal.machine p).safe s", head.path,
        "exact (boundEvidence p h).rules.safe")
    add("vectorEnabled", f"∀ s, {inv} s → (VectorGoal.machine p).guard s → ∃ a, (VectorGoal.machine p).allowed s a", choice.path,
        "exact (boundEvidence p h).rules.progress")
    premise = f"∀ s a, {inv} s → (VectorGoal.machine p).guard s → (VectorGoal.machine p).allowed s a → "
    add("vectorPreserve", premise+f"{inv} ((VectorGoal.machine p).step s a)", update.path,
        "exact (boundEvidence p h).rules.preserve")
    add("vectorDecrease", premise+"VectorGoal.rank p ((VectorGoal.machine p).step s a) < VectorGoal.rank p s", head.path+"/3",
        "exact (boundEvidence p h).rules.decrease")
    add("vectorExit", f"∀ s, {inv} s → ¬(VectorGoal.machine p).guard s → VectorGoal.post p ((VectorGoal.machine p).answer s)", exit_.path,
        "exact (boundEvidence p h).rules.exit")
    add("checkedVector", "VectorGoal.dataSafe p ∧ ORProof.Loop.Within (VectorGoal.machine p) (VectorGoal.post p) (VectorGoal.rank p (VectorGoal.initial p) + 1) (VectorGoal.initial p)",
        "/body", f"""have rules : ORProof.Loop.Obligations (VectorGoal.machine p) (VectorGoal.post p) {inv} (VectorGoal.rank p) :=
    ⟨vectorSafe p h, vectorEnabled p h, vectorPreserve p h, vectorDecrease p h, vectorExit p h⟩
  exact ⟨vectorData p h, ORProof.Loop.sound _ _ rules _ (vectorInit p h)⟩""", [n["name"] for n in nodes])
    source += "".join(f"run_cmd ORProof.audit `{n['name']}\n" for n in nodes)
    files = ("ORProof/Loop.lean", "ORProof/Indexed.lean", "ORProof/Audit.lean", "lean-toolchain",
             "lake-manifest.json", "lakefile.toml", "kernel.py", "loops.py", "receipts.py", "vector.py",
             "../core/program/lower.py", "../core/math/terms.py", "../core/problem/__init__.py",
             "../core/contracts/spec.py", "../core/analysis/spec.py", "../frontends/program_text.py")
    scope = dict(rule=RULE, subject=subject.id, task=task.id, program=program.id,
                 contract=task.contract.id, problem=program.problem, domain=task.contract.scope,
                 actions=task.contract.actions, trust=task.trust, computation=task.computation.id,
                 reference=task.reference_id, algorithm_class=task.algorithm_class.id,
                 sources={k: digest((ROOT/k).read_text(encoding="utf8")) for k in files},
                 target_sha256=digest(source), library=hashes,
                 proof_lines=dict(start=offset, locations=locations))
    for node in nodes:
        node["id"] = identity("vector-goal.v1", [scope, node["name"], node["formula"], node["dependencies"]])
    return dict(schema="orproof.loop-graph.v1", scope=scope, root="checkedVector", nodes=nodes), source


def verify(program, task, paths, saved=_UNSAVED):
    graph, source = generate(program, task, paths)
    report = check_generated(graph, source, "ORProof.Indexed", saved)
    report["trust"]["library_execution"] = "host_reviewed"
    loc = graph["scope"]["proof_lines"]
    report["library_errors"] = []
    for line, column in re.findall(r"Replay.lean:(\d+):(\d+): error:", report.get("log", "")):
        index = int(line)-loc["start"]
        if 0 <= index < len(loc["locations"]):
            key, num = loc["locations"][index]
            report["library_errors"].append(dict(file=key, line=num, column=int(column)))
    return report
