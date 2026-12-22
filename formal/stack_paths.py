"""Check an entire branching execution tree against a typed program and its original contract."""
from core.math import Diagnostic, Vector, identity
from core.revision import require
from core.wire import REPORT
from formal import kernel, stack_machine
from formal.expected import Expectations, literal

MAX_PATHS = 64
MAX_EVENTS = 1024


class Encode(stack_machine.Encode):
    def instruction(self, p, b):
        if b.op != "choose":
            return super().instruction(p, b)
        key, size, test, score, fallback = b.args
        return (f".choose {stack_machine.slot(key)} {self.term(size)} {self.term(test)} "
                f"{self.term(score)} {str(fallback).lower()}")

    def event(self, e):
        pick = None
        if e["op"] == "choose":
            pick = dict(allowed=e["allowed"], preferred=e["preferred"],
                        action=e.get("action"), fallback=e.get("fallback", False))
        return dict(event=super().event(e), pick=pick)

    def bundle(self, runs, selected):
        require(0 < len(runs) <= MAX_PATHS and type(selected) is int and 0 <= selected < len(runs),
                "E_COVERAGE", "/paths", "nonempty complete tree and default index", len(runs))
        steps = [len(e["trace"]) for e in runs]
        require(min(steps) > 0 and sum(steps) <= MAX_EVENTS, "E_BUDGET", "/paths",
                f"1..{MAX_EVENTS} total events", sum(steps))
        paths = []
        for e in runs:
            report = self.report(e)
            actions = [m["pick"]["action"] for m in report["events"]
                       if m["pick"] and not m["pick"]["fallback"]]
            require(identity("actions", actions) == identity("actions", e["actions"]),
                    "E_EVIDENCE", "/actions", "all actions in event order", "mismatch")
            paths.append(report)
        return dict(paths=paths, selected=selected, maxSteps=max(steps))


def generate(model, keys, data, contract, all_actions, bundle, points):
    ir = literal(REPORT.encode(keys, "/keys").decode())
    source = f"readStackMachine {ir} {literal(data)}"
    policy = "readActionContract "+literal(contract)
    observed = "readStackPaths "+literal(REPORT.encode(bundle, "/tree").decode())
    require(all(type(cell) is list and all(type(x) is int for x in cell)
                for point in points for cell in point), "E_ENCODING", "/points", "integer rows", "invalid")
    array = stack_machine.array
    decisions = array(array(array(f"({x})" for x in cell) for cell in point) for point in points)
    mode = "true" if all_actions else "false"
    checks = Expectations()
    library = ("gathered", "coverage", "certified")
    checks.require("StackPaths", *library)
    definitions = [("sourceMachine", "Program", source), ("machine", "Program", model),
                   ("contractMode", "Bool", policy), ("tree", "Bundle", observed),
                   ("decisions", "List (List Cell)", decisions)]
    code = """import ORProof.StackPaths
open ORProof.StackMachine ORProof.StackPaths
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
"""
    for name, kind, value in definitions:
        checks.data(name, kind, value)
        code += f"def {name} : {kind} := {value}\n"
    decision = 'by first | decide +kernel | fail "ORPROOF_PATHS_REJECTED"'
    goals = [
        ("translation", "sourceMachine = machine", "rfl"),
        ("quantifier", "contractMode = "+mode, "rfl"),
        ("answersBound", "tree.paths.map Path.answer = decisions", decision),
        ("completeTree", "ORProof.StackPaths.Certified sourceMachine contractMode tree",
         "by\n  rw [translation, quantifier]\n  exact ORProof.StackPaths.certified ("+decision+")"),
    ]
    names = ["ORProof.StackPaths."+k for k in library]
    for name, statement, proof in goals:
        checks.theorem(name, statement)
        names.append(name)
        code += f"theorem {name} : {statement} := {proof}\n"
    return checks.attach(code+"".join(f"run_cmd ORProof.audit `{name}\n" for name in names), names)


def certify(current, data, contract, row):
    program = current.revision.program
    mode = current.analysis.contract.actions
    require(row["actions"] == mode and mode in ("all", "fixed") and row["coverage"] == "complete",
            "E_COVERAGE", "/paths", "complete contract", row["coverage"])
    runs, points = [], []
    for leaf in row["paths"]:
        e, proof = leaf["execution"], leaf["proof"]
        require(e["program"] == program.id and e["instance"] == current.instance.id and
                e["subject"] == program.bind(current.analysis).id and
                e["status"] in ("execution_checked", "counterexample") and proof and
                proof["revision"] == current.id and proof["scope"] == "instance_decision" and
                proof["status"] == leaf["verdict"] and proof["point"] == e["output"]["point"],
                "E_EVIDENCE", "/paths", "each execution bound to a checked decision", "mismatch")
        runs.append(e)
        point = proof["point"]
        points.append([point[d.name] if isinstance(d.kind, Vector) else [point[d.name]]
                       for d in current.instance.problem.decisions])
    enc = Encode(current)
    bundle = enc.bundle(runs, row["selected"])
    source, names = generate(enc.model(), enc.keys(), data, contract, mode == "all", bundle, points)
    version = kernel.build(kernel.ROOT)
    build = kernel.lake(kernel.ROOT, "build", "ORProof.StackPaths", "ORProof.Expected")
    require(build.returncode == 0, "E_KERNEL", "/build", "compiled stack paths", "failed")
    status, axioms, log = kernel.audited_module(kernel.ROOT, source, names)
    if status != "accepted":
        raise Diagnostic("E_KERNEL", "/paths", "complete branching execution", log[-600:])
    return dict(module=kernel.digest(source), toolchain=version, axioms=axioms, task=current.task_ref,
                revision=current.id, program=program.id, instance=current.instance.id, data=kernel.digest(data),
                contract=kernel.digest(contract), typed=identity("stack-machine.keys", enc.keys()),
                record=identity("stack-paths.runs", runs), scope="complete_typed_instance_tree",
                paths=len(runs), selected=row["selected"], actions=mode, max_steps=bundle["maxSteps"],
                translation="host_parser_and_typed_cfg", runtime_refinement="open",
                complexity="open", family="open")
