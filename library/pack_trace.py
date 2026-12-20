"""Reviewed single-execution trace profiles for binary selection programs."""
from core.math import Diagnostic, identity
from core.program import lower
from core.program.implementation import binding
from formal import kernel, monitored
from formal.structured import emit, need
from frontends.program_text import parse
from library import table_program as tp
from library.knapsack import _model

SCAN_LAYOUT = [tp.LAYOUT[i] for i in (6, 2, 8)]
FILES = (*tp.SOURCES, "ORProof/Monitor.lean", "ORProof/Scan.lean", "ORProof/Head.lean",
         "ORProof/KnapsackLoop.lean", "ORProof/TableLoop.lean", "ORProof/Knapsack.lean",
         "ORProof/Indexed.lean", "ORProof/Loop.lean", "ORProof/Audit.lean", "monitored.py",
         "../library/pack_trace.py", "../library/knapsack.py", "kernel.py", "lean-toolchain")
COMMON = ["ORProof.Monitor.Program.sound", "ORProof.Monitor.walk_sound", "ORProof.Monitor.agrees",
          "Observed.erase", "Observed.exactTrace", "Observed.checked"]
SCAN = ["ORProof.Structured.Head.invariant", "ORProof.Scan.invariant", "ORProof.Scan.advance",
        "ORProof.Scan.correct", "Extracted.agreement", "Extracted.feasible"]

OPEN = """
open ORProof ORProof.Indexed ORProof.Structured ORProof.Knapsack
open ORProof.TableProgram (Frame)
noncomputable section
set_option linter.unusedVariables false
"""
SCAN_END = """
theorem agreement : program = ORProof.Scan.program := by rfl

theorem feasible (n W : Nat) (w : Vec) (v : Values) :
    ∃ t, program n W w v {} = some t ∧ Knapsack.feasible w n W t.answer ∧
      weight w n t.answer = t.used := by
  rw [agreement]
  exact Scan.correct n W w v

end
end Extracted
"""


def render(program, data, events, answer, text):
    need(len(program.procedures)==1, "/program", "single procedure")
    proc = program.procedures[0]
    # Layout only proposes a profile. The kernel still compares the full program.
    table = len(proc.layout) == len(tp.LAYOUT)
    layout = tp.LAYOUT if table else SCAN_LAYOUT
    bare = emit(proc, tp.INPUTS, layout, "x")
    code, rows = monitored.render(proc, tp.INPUTS, layout, "x", events)
    if table:
        need(len(text) <= 4096, "/program", "canonical table source")
        header = tp.render_source(bare, text, tp._names(text))
        imported, extra = tp.NAMES + tp.SOURCE_NAMES, []
        proof = "optimal"
    else:
        header = ("import ORProof.Scan\nimport ORProof.Audit\nnamespace Extracted\n" + OPEN
                  + 'local infixr:60 " ;;ₛ " => ORProof.Structured.seq\n' + bare + SCAN_END)
        imported, extra = [], SCAN
        proof = "feasible"
    n, cap = data["n"], data["capacity"]
    need(type(n) is int and 0 <= n <= 256 and type(cap) is int and cap >= 0
         and all(type(x) is int and x.bit_length() <= 256 for x in [cap,*data["w"],*data["v"]]),
         "/instance", "small integer vectors")
    need(type(answer) is list and len(answer)==n and all(type(x) is int and x in (0,1) for x in answer),
         "/answer", "binary answer")
    link = ("TableSource.interpret FromText.submitted FromText.names = some Extracted.program ∧"
            if table else "")
    connect = "refine ⟨FromText.link, ?_⟩" if table else ""
    quality = (f"∀ y, feasible weights {n} {cap} y → value values {n} y ≤ value values {n} t.answer"
               if table else f"weight weights {n} t.answer = t.used")
    conclusion = ("exact ⟨t, run, out, log, props.2.2.1, props.2.2.2.2.1⟩" if table
                  else "exact ⟨t, run, out, log, props.1, props.2⟩")
    source = ("import ORProof.Monitor\n" + header + "\nnamespace Observed\n" + OPEN +
              'local infixr:60 " ;;ₛ " => ORProof.Monitor.seq\n' + code + f"""

theorem erase (n W : Nat) (w : Vec) (v : Values) :
    (program n W w v).code = Extracted.program n W w v := by rfl

set_option maxRecDepth 8000
set_option maxHeartbeats 2500000
def weights : Vec := fun i => ({list(data['w'])} : List Nat)[i]?.getD 0
def values : Values := fun i => ({list(data['v'])} : List Int)[i]?.getD 0
def events : List (List Int) := {rows}
def observedAnswer : List Nat := {answer}
def trace := program {n} {cap} weights values
def solution (s : Frame) := (List.range {n}).map s.answer

theorem exactTrace : Monitor.observe trace {{}} solution = some (observedAnswer, events) := by
  decide +kernel

theorem checked : {link}
    ∃ t, Extracted.program {n} {cap} weights values {{}} = some t ∧
      solution t = observedAnswer ∧ trace.run {{}} [] = some (t, events.reverse) ∧
      feasible weights {n} {cap} t.answer ∧ ({quality}) := by
  {connect}
  obtain ⟨t, run, out, log⟩ := Monitor.agrees _ _ _ _ _ exactTrace
  unfold trace at run
  rw [erase] at run
  obtain ⟨u, exec, props⟩ := Extracted.{proof} {n} {cap} weights values
  have same := Option.some.inj (exec.symm.trans run)
  subst u
  {conclusion}

end
end Observed
""")
    names = [*extra, *COMMON]
    source += "".join(f"run_cmd ORProof.audit `{k}\n" for k in names)
    return source, imported + names, proof


def check(current, execution, text):
    program, task, instance = current.revision.program, current.analysis, current.instance
    data = _model(instance)
    need(current.parent is None and kernel.digest(text) == current.sources["program"]["sha256"]
         and lower(instance.problem,parse(text)[0]).id == program.id,
         "/source", "unchanged program declaration")
    need(execution.get("program")==program.id and execution.get("instance")==instance.id
         and execution.get("task")==task.id and execution.get("subject")==program.bind(task).id
         and execution.get("implementation")==binding(program,task)
         and execution.get("status") in ("execution_checked","counterexample")
         and execution.get("actions")==[] and execution.get("arrived")=={},
         "/execution", "current deterministic run")
    output = execution.get("output")
    need(type(output) is dict and set(output)=={"kind","point"} and output["kind"]=="solution"
         and type(output["point"]) is dict and set(output["point"])=={"x"},
         "/output", "binary selection")
    events = execution.get("trace")
    source, names, guarantee = render(program, data, events, output["point"]["x"], text)
    # Source recognition imports the reference program, not its correctness proof.
    modules = ("ORProof.TableSource","ORProof.TableCorrect") if guarantee=="optimal" else ("ORProof.Scan",)
    built = kernel.lake(kernel.ROOT, "build", "ORProof.Audit", "ORProof.Monitor", *modules)
    if built.returncode:
        raise Diagnostic("E_KERNEL", "/trace", "trace dependencies", "build failed")
    status, axioms, _ = kernel.audited_module(kernel.ROOT, source, names)
    if status!="accepted" or set(axioms)!=set(names):
        raise Diagnostic("E_KERNEL", "/trace", "complete execution proof", status)
    return dict(status="proved", theorem="Observed.checked", scope="single_execution",
                guarantee=guarantee, program=program.id, instance=instance.id,
                subject=execution["subject"], implementation=execution["implementation"]["id"],
                event_count=len(events), encoded_by="typed_cfg_trusted",
                source_binding="canonical_lean" if guarantee=="optimal" else "python",
                source_sha256=kernel.digest(text), events=identity("execution.events.v1",events),
                interpreter_family="open", resource_cost="open",
                sources={p:kernel.digest((kernel.ROOT/p).read_text(encoding="utf8")) for p in FILES},
                module=kernel.digest(source), target_source=source, axioms=axioms)
