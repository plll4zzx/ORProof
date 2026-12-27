"""Encode deterministic typed control flow without unrolling any loop or recursive call."""
from core.analysis.spec import PHASES
from core.math import Diagnostic, Vector, identity
from core.program.cost import UNITS
from core.revision import require
from core.wire import REPORT
from formal import kernel
from formal.expected import Expectations, literal

OPS = {"+": "add", "-": "sub", "*": "mul", "min": "min", "max": "max",
       "==": "eq", "<": "lt", "<=": "le", "and": "both", "or": "either"}


def array(items):
    return "["+", ".join(items)+"]"


def natural(ty):
    return "true" if ty == "Nat" else "false"


def slot(key):
    require(key.startswith("@") and key[1:].isascii() and key[1:].isdigit(),
            "E_ENCODING", "/slot", "typed slot", key)
    return int(key[1:])


def components(procs):
    edges = {p.name: {b.args[1] for b in p.blocks if b.op == "call"} for p in procs}
    for key in edges:
        for name in edges:
            if key in edges[name]:
                edges[name].update(edges[key])
    return edges


class Encode:
    def __init__(self, current):
        self._bind(current.revision.program, current.instance)

    @classmethod
    def from_program(cls, program, instance):
        enc = cls.__new__(cls)
        enc._bind(program, instance)
        return enc

    def _bind(self, program, instance):
        self.procs = program.procedures
        self.index = {p.name: i for i, p in enumerate(self.procs)}
        self.inputs = dict(instance.parameters)
        self.params = {name: i for i, name in enumerate(self.inputs)}
        self.edges = components(self.procs)

    def ref(self, key):
        if key in self.params:
            return f"(.input {self.params[key]})"
        return f"(.slot {slot(key)})"

    def term(self, t):
        kind = t.kind.element if isinstance(t.kind, Vector) else t.kind
        require(kind in ("Nat", "Int", "Bool"), "E_ENCODING", t.path, "integer or test", str(kind))
        if t.op == "literal":
            require(type(t.value) in (bool, int), "E_ENCODING", t.path, "integer literal", "other")
            return f"(.num ({int(t.value)}))"
        if t.op == "local":
            return f"(.localVar {t.value})"
        if t.op == "global":
            return ".result" if t.value == "result" else f"(.load {self.ref(t.value)})"
        if t.op == "at":
            vec, pos = t.args
            require(vec.op == "global", "E_ENCODING", t.path, "bound vector", vec.op)
            return f"(.index {self.ref(vec.value)} {self.term(pos)})"
        if t.op == "sum":
            return f"(.sum {self.term(t.args[0])} {self.term(t.args[1])})"
        if t.op == "maximum":
            size, body, empty = t.args
            return f"(.maximum {self.term(size)} {self.term(body)} {self.term(empty)})"
        if t.op == "ceil_div":
            a, b = t.args
            return f"(.ceilDiv {self.term(a)} {self.term(b)})"
        require(t.op in OPS, "E_ENCODING", t.path, "supported integer operation", t.op)
        return f"(.bin .{OPS[t.op]} {self.term(t.args[0])} {self.term(t.args[1])})"

    def maybe(self, t):
        return "none" if t is None else f"(some {self.term(t)})"

    def terms(self, ts):
        return array(self.term(t) for t in ts)

    def instruction(self, p, b):
        op, a = b.op, b.args
        if op in ("state", "let"):
            key, rhs, size = a
            vec = "true" if size is not None or isinstance(rhs.kind, Vector) else "false"
            return f".init {slot(key)} {vec} {self.maybe(size)} {self.term(rhs)}"
        if op == "update":
            require(all(i is None or not isinstance(rhs.kind, Vector) for _, i, rhs in a),
                    "E_ENCODING", b.path, "scalar indexed write", "vector element")
            return ".update "+array(f"⟨{slot(k)}, {self.maybe(i)}, {self.term(t)}⟩" for k, i, t in a)
        if op == "while":
            return f".loop {self.term(a[0])} {self.terms(a[1])} {self.term(a[2])}"
        if op in ("if", "assert"):
            return (".branch " if op == "if" else ".check ")+self.term(a[0])
        if op == "phase":
            return f".phase {PHASES.index(a[0])}"
        if op == "call":
            key, target, args, recursive = a
            require(recursive == (p.name in self.edges[target]), "E_ENCODING", b.path,
                    "call graph recursion", recursive)
            return f".call {slot(key)} {self.index[target]} {self.terms(args)} {str(recursive).lower()}"
        if op == "return":
            if p.result is None:
                return ".finish "+self.terms(t for _, t in a)
            return ".ret "+self.term(a[0])
        raise Diagnostic("E_ENCODING", b.path, "deterministic integer instruction", op)

    def proc(self, p):
        require(all(k in ("Int", "Nat") for _, k in p.params) and p.result in ("Int", "Nat", None)
                and all((k.element if isinstance(k, Vector) else k) in ("Nat", "Int") for _, k, _ in p.layout),
                "E_ENCODING", "/procedure", "integer storage and scalar procedure boundaries", p.name)
        params = array(f"({slot(x)}, {natural(k)})" for x, k in p.params)
        blocks = array(f"⟨{self.instruction(p,b)}, {max(0,b.next)}, {max(0,b.alternate)}⟩" for b in p.blocks)
        level = len({p.name} | self.edges[p.name])
        return (f"⟨{level}, {len(p.layout)}, {params}, {self.terms(p.requires)}, {self.terms(p.ensures)}, "
                f"{natural(p.result)}, {self.maybe(p.decreases)}, {p.entry}, {blocks}⟩")

    def model(self):
        inputs = []
        for x in self.inputs.values():
            xs = x if isinstance(x, (tuple, list)) else [x]
            require(all(type(v) is int for v in xs), "E_ENCODING", "/instance", "integer inputs", "other")
            inputs.append(array(f"({v})" for v in xs))
        return f"⟨{array(inputs)}, {array(self.proc(p) for p in self.procs)}⟩"

    def keys(self):
        return dict(parameters=list(self.params), procedures=[p.key() for p in self.procs])

    def event(self, e):
        i, pc = self.index[e["procedure"]], e["block"]
        require(e["op"] == self.procs[i].blocks[pc].op, "E_EVIDENCE", "/trace", "original operation", pc)
        return dict(proc=i, pc=pc, depth=e["depth"], taken=e.get("taken"), rank=e.get("rank"),
                    result=e.get("value"), phase=PHASES.index(e["phase"]) if "phase" in e else None,
                    observations=[[self.params[k], j] for k, j in e.get("observations", [])],
                    writes=[[slot(k), [j,x]] for k,j,x in e.get("assignments", [])])

    def report(self, execution):
        cost = execution["cost"]
        output = execution["output"]["point"]
        last = execution["trace"][-1]
        block = self.procs[0].blocks[last["block"]]
        require(last["procedure"] == self.procs[0].name and block.op == "return" and
                set(output) == {k for k,_ in block.args}, "E_EVIDENCE", "/exit", "main return", "different")
        answer = [output[k] if isinstance(t.kind, Vector) else [output[k]] for k,t in block.args]

        def counts(row):
            require(set(row) == set(UNITS) and row["solver_calls"] == row["region_work"] == 0,
                    "E_EVIDENCE", "/cost", "interpreter units only", "mismatch")
            return dict(steps=row["steps"], reads=row["reads"], writes=row["writes"],
                        comparisons=row["comparisons"], indexed=row["vector_updates"])

        require(set(cost["phases"]) == set(PHASES) and set(cost["calls"]) <= set(self.index),
                "E_EVIDENCE", "/cost", "declared phases and procedures", "extra or missing")
        locations = {b.path: (i,j) for i,p in enumerate(self.procs) for j,b in enumerate(p.blocks)}
        loops = sorted([[self.index[x["procedure"]], [x["block"], 0]], x["iterations"]]
                       for x in cost["loop_iterations"])
        sites = []
        for update in cost["vector_updates"]:
            i, j = locations[update["path"]]
            sites.append([[i, [j, PHASES.index(update["phase"])]], update["count"]])
        return dict(events=[self.event(e) for e in execution["trace"]], answer=answer,
                    account=dict(total=counts(execution["counts"]),
                                 phases=[counts(cost["phases"][k]) for k in PHASES],
                                 calls=[cost["calls"].get(p.name, 0) for p in self.procs],
                                 loops=loops, sites=sorted(sites),
                                 peakFrames=cost["peak_frames"], peakCells=cost["peak_local_vector_cells"]))


def generate(model, keys, data, report, decision):
    ir = literal(REPORT.encode(keys, "/keys").decode())
    decoded = f"readStackMachine {ir} {literal(data)}"
    observed = "readStackReport "+literal(REPORT.encode(report, "/observed").decode())
    checks = Expectations()
    library = ("replay_iff", "exact", "final_no_step", "deterministic", "unique")
    checks.require("StackMachine", *library)
    checks.data("sourceMachine", "Program", decoded)
    checks.data("machine", "Program", model)
    checks.data("observed", "Report", observed)
    require(all(type(row) is list and all(type(v) is int for v in row) for row in decision),
            "E_ENCODING", "/point", "integer decision cells", "invalid")
    point = array(array(f"({v})" for v in row) for row in decision)
    checks.data("decision", "List Cell", point)
    checks.theorem("answerBound", "observed.answer = decision")
    checks.theorem("translation", "sourceMachine = machine")
    checks.theorem("completeRun", "Certified sourceMachine observed")
    checks.theorem("onlyRun", "∀ r, Certified sourceMachine r → r = observed")
    names = ["ORProof.StackMachine."+k for k in library] + ["translation", "completeRun", "onlyRun", "answerBound"]
    # Avoid Lean's secondary diagnostic reduction of an entire rejected execution.
    # Only the kernel decision can close either concrete equality.
    code = f"""import ORProof.StackDecode
open ORProof.StackMachine
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
def sourceMachine : Program := {decoded}
def machine : Program := {model}
def observed : Report := {observed}
def decision : List Cell := {point}
theorem answerBound : observed.answer = decision := by first | decide +kernel | fail "ORPROOF_STACK_REJECTED"
theorem translation : sourceMachine = machine := rfl
theorem completeRun : Certified sourceMachine observed := by
  rw [translation]
  exact (ORProof.StackMachine.exact machine observed).mp (by first | decide +kernel | fail "ORPROOF_STACK_REJECTED")
theorem onlyRun : ∀ r, Certified sourceMachine r → r = observed :=
  fun _ h => ORProof.StackMachine.unique h completeRun
"""
    return checks.attach(code+"".join(f"run_cmd ORProof.audit `{name}\n" for name in names), names)


def certify(current, data, execution, decision):
    """Bind the unique execution of the current CFG to the independently reviewed point."""
    program = current.revision.program
    require(execution["program"] == program.id and execution["instance"] == current.instance.id
            and execution["subject"] == program.bind(current.analysis).id
            and execution["status"] in ("execution_checked", "counterexample") and not execution["actions"],
            "E_EVIDENCE", "/execution", "completed deterministic run on this revision", "mismatch")
    require(0 < len(execution["trace"]) <= 1024, "E_BUDGET", "/trace",
            "1..1024 executed instructions", len(execution["trace"]))
    backend = Encode(current)
    model, keys, report = backend.model(), backend.keys(), backend.report(execution)
    point = [decision[d.name] if isinstance(d.kind, Vector) else [decision[d.name]]
             for d in current.instance.problem.decisions]
    source, names = generate(model, keys, data, report, point)
    version = kernel.build(kernel.ROOT)
    build = kernel.lake(kernel.ROOT, "build", "ORProof.StackDecode", "ORProof.Expected")
    require(build.returncode == 0, "E_KERNEL", "/build", "compiled stack semantics", "failed")
    status, axioms, log = kernel.audited_module(kernel.ROOT, source, names)
    if status != "accepted":
        raise Diagnostic("E_KERNEL", "/execution", "complete deterministic execution", log[-600:])
    return dict(module=kernel.digest(source), toolchain=version, axioms=axioms, task=current.task_ref,
                revision=current.id, program=program.id, instance=current.instance.id, data=kernel.digest(data),
                typed=identity("stack-machine.keys", keys), record=identity("stack-machine.run", execution),
                scope="unique_typed_instance_execution", translation="host_parser_and_typed_cfg",
                runtime_refinement="open", complexity="open", family="open")
