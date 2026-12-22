"""Certify an executable branching loop against the all-action proof and runtime traces."""
from core.math import Diagnostic, identity
from core.revision import require
from core.wire import REPORT
from formal import kernel
from formal.expected import Expectations, literal
from formal.loops import _expr
from formal.obligations import _declaration
from formal.path_goals import Generator

LIBRARY = ("steps_length", "candidate_iff", "progress", "coverage", "default_covered", "cost", "nonempty",
           "included", "sound", "exact_paths", "preferred_path", "certified")


class Machine:
    """Expand typed successors separately from the proof generator's path traversal."""

    def __init__(self, proc, head, params):
        self.proc, self.head = proc, head
        self.slots = {slot: i for i, (slot, _, _) in enumerate(proc.layout)}
        self.inputs = {d.name: f"p.i{i}" for i, d in enumerate(params)}
        env = self.inputs.copy()
        for b in proc.blocks[:head]:
            env[b.args[0]] = _expr(b.args[1], env)
        self.initial = self.store(env)
        state = {**self.inputs, **{key: f"s.v{i}" for key, i in self.slots.items()}}
        self.code, self.width, self.writes = self.expand(head, state, 0)

    def store(self, env):
        return "(Store.mk " + " ".join(env[slot] for slot in self.slots) + ")"

    def expand(self, pc, env, depth):
        if depth and pc == self.head:
            return f"(Code.back {self.store(env)})", 0, 0
        require(0 <= pc < len(self.proc.blocks) and depth <= 256,
                "E_ENCODING", "/paths", "bounded acyclic segment", pc)
        b = self.proc.blocks[pc]
        if b.op == "hole":
            return "Code.stuck", 0, 0
        if b.op == "return":
            return f"(Code.answer {pc} {_expr(b.args[0][1], env)})", 1, 0
        if b.op == "update":
            writes = {key: _expr(rhs, env) for key, _, rhs in b.args}
            items = ", ".join(f"({self.slots[key]}, {value})" for key, value in writes.items())
            tail, width, tally = self.expand(b.next, {**env, **writes}, depth+1)
            event = f"{{pc := {pc}, writes := [{items}]}}"
            return f"(Code.step {event} {tail})", width+1, tally+len(writes)
        if b.op in ("if", "while", "assert"):
            test = _expr(b.args[0], env)
            rank = f"(some {_expr(b.args[2], env)})" if b.op == "while" else "none"
            yes, y, wy = self.expand(b.next, env, depth+1)
            no, n, wn = ("Code.stuck", 0, 0) if b.op == "assert" else self.expand(b.alternate, env, depth+1)
            return f"(Code.test {pc} {rank} (decide ({test})) {yes} {no})", 1+max(y, n), max(wy, wn)
        require(b.op == "choose", "E_ENCODING", b.path, "branching scalar loop", b.op)
        slot, size, guard, score, fallback = b.args
        action = f"v{depth}"
        new = {**env, slot: action}
        yes, y, wy = self.expand(b.next, new, depth+1)
        no, n, wn = self.expand(b.alternate, env, depth+1) if fallback else ("Code.stuck", 0, 0)
        return (f"(Code.offer {pc} {size.value} (fun {action} => decide ({_expr(guard, new)})) "
                f"(fun {action} => {_expr(score, new)}) (fun {action} => {yes}) {no})", 1+max(y, n), max(1+wy, wn))


def generate(program, task, cases, rows):
    """No report text is executed. Decode observations as data in the kernel module."""
    g = Generator(program, task)
    header, nodes, definitions, target, proof = g.generate()
    machine = Machine(g.proc, g.head, task.contract.problem.params)
    require(len(rows) == len(cases) > 0, "E_COVERAGE", "/cases", "all inputs", len(rows))
    checks = Expectations()
    checks.require("PathExecution", *LIBRARY)
    checks.require("Paths", "total", "pick_spec")
    names = ["ORProof.PathExecution."+k for k in LIBRARY] + ["ORProof.Paths.total", "ORProof.Paths.pick_spec"]
    pieces = ["import ORProof.PathExecution\n", header, "open ORProof.PathExecution\n",
              "set_option maxHeartbeats 16000000\nset_option maxRecDepth 12000\n"]

    def data(name, kind, value):
        checks.data(name, kind, value)
        pieces.append(f"def {name} : {kind} := {value}\n")

    def theorem(name, goal, body):
        checks.theorem(name, goal)
        names.append(name)
        pieces.append(f"theorem {name} : {goal} := {body}\n")

    facts = {node["label"]: _declaration(node) for node in nodes}
    pieces.extend(facts.values())
    pieces.append(definitions)
    theorem("checkedPaths", "∀ "+target.replace(") : Within", "), Within"), "fun p hi => "+proof)
    data("machine", "Inputs → Store → Code Store", "fun p s => "+machine.code)
    checks.data("initial", "Inputs → Store", "fun p => "+machine.initial)
    checks.data("inv", "Inputs → Store → Prop", "fun p s => "+g.invariant(g.state))
    checks.data("rank", "Inputs → Store → Int", "fun p s => "+_expr(g.rank, g.state))
    feasible, optimal = g.post("x")
    checks.data("post", "Inputs → Int → Prop",
                f"fun p x => ({feasible}) ∧ (∀ y : Int, ({g.post('y')[0]}) → {optimal})")
    theorem("matchesBody", "∀ p s, erase (machine p s) = body p s",
            "by intro p s; simp only [machine,erase,body,decide_eq_true_eq]")
    for unit, bound, lemma, result in (("steps", machine.width, "widthBound", "allExecutions"),
                                       ("writes", machine.writes, "writeBound", "allWrites")):
        theorem(lemma, f"∀ p s, Bound .{unit} (machine p s) {bound}",
                "by intro p s; simp [machine,Bound,charge]")
        theorem(result, f"""∀ (p : Inputs), ({g.assumptions}) →
      Certified .{unit} (machine p) (initial p) (post p)
        ((rank p (initial p)).toNat + 1) {bound} {machine.head}""",
                f"""by
  intro p hi
  apply certified .{unit} (machine p) (inv p) (rank p) _ _ _ _ _ ({lemma} p)
  simpa only [matchesBody] using checkedPaths p hi""")
    for i, (case, row) in enumerate(zip(cases, rows)):
        require(row["instance"] == case.id and all(type(row[k]) is int and row[k] >= 0
                for k in ("fuel", "max_steps", "max_writes")), "E_EVIDENCE", "/cases", "bound input and natural costs", i)
        values = dict(case.parameters)
        args = " ".join(f"({values[k]} : Int)" for k in machine.inputs)
        data(f"input{i}", "Inputs", "Inputs.mk "+args)
        p = f"input{i}"
        theorem(f"validInput{i}", f"(fun p : Inputs => {g.assumptions}) {p}", "by decide +kernel")
        fuel = f"((rank {p} (initial {p})).toNat + 1)"
        theorem(f"budget{i}", f"{fuel} = {row['fuel']} ∧ "
                f"{machine.head} + {machine.width} * {fuel} = {row['max_steps']} ∧ "
                f"{machine.head} + {machine.writes} * {fuel} = {row['max_writes']}", "by decide +kernel")
        for field, mode in (("paths", task.contract.actions == "all"), ("preferred", False)):
            observed = row[field]
            costs = [[r["steps"], r["writes"]] for r in observed]
            events = [{k: v for k, v in r.items() if k not in ("steps", "writes")} for r in observed]
            text = REPORT.encode(events, "/outcomes").decode()
            counts = REPORT.encode(costs, "/counts").decode()
            label = f"{field}{i}"
            data(label, "List Outcome", "readOutcomesJson "+literal(text))
            data(label+"Costs", "List (Nat × Nat)", "readChargesJson "+literal(counts))
            theorem("counts_"+label,
                    f"{label}.map (charges {machine.head}) = {label}Costs", "by decide +kernel")
            theorem("matches_"+label,
                    f"execute {str(mode).lower()} (machine {p}) {fuel} (initial {p}) = {label}",
                    "by decide +kernel")
    pieces.extend(f"run_cmd ORProof.audit `{name}\n" for name in names)
    return checks, "".join(pieces), names, machine


def certify(program, task, cases, rows):
    checks, source, names, machine = generate(program, task, cases, rows)
    code, names = checks.attach(source, names)
    version = kernel.build(kernel.ROOT)
    build = kernel.lake(kernel.ROOT, "build", "ORProof.PathExecution", "ORProof.Expected")
    require(build.returncode == 0, "E_KERNEL", "/build", "compiled path semantics", "failed")
    status, axioms, log = kernel.audited_module(kernel.ROOT, code, names)
    if status != "accepted":
        raise Diagnostic("E_KERNEL", "/paths", "verified family and exact ordered observations", log[-800:])
    return dict(module=kernel.digest(code), toolchain=version, axioms=axioms, program=program.id, task=task.id,
                setup_steps=machine.head, steps_per_visit=machine.width,
                writes_per_visit=machine.writes, observations=identity("path-executions", rows),
                translation="typed_cfg_host", runtime_refinement="open", cost=["steps", "writes"])
