"""Select existing universal proof backends from the typed program and contract."""
import re
from .cost import measured
from . import composition, modules
from core.math import Diagnostic, Vector, identity
from core.program import lower
from formal import kernel, loops, vector, vector_fold
from formal.obligations import Prover
from formal.path_goals import Generator as Paths
from frontends.obligations import _changes, _bindings


def path_proof(program,task,previous):
    engine = Prover()
    prior = None
    # Reconstruct and check earlier leaves in this process. Never deserialize
    # proof state or run a module from the previous evidence directory.
    typed = previous.get("typed") if previous else None
    if isinstance(typed,dict) and typed.get("task")==task.id:
        old = measured("revision",lower,task.contract.problem,previous["syntax"])
        if old.id!=typed.get("program"):
            raise ValueError("previous typed program mismatch")
        try:
            Paths(old,task).generate()
        except Diagnostic as exc:
            if exc.code!="E_ENCODING":
                raise
        else:
            prior = measured("prior_proof",engine.check,old,task)
    result = measured("incremental_proof" if prior else "proof",engine.check,program,task)
    if prior:
        cold = measured("cold_proof",Prover().check,program,task,cold=True)
        def verdict(row):
            return identity("paths.result",{k:v for k,v in row.items() if k!="work"})
        if verdict(cold)!=verdict(result):
            raise ValueError("cold and incremental path proof disagree")
        result.update(changes=_changes(prior,result),cold_checked=True,cold_work=cold["work"])
    result.update(backend="paths",program_theorem=result["status"] if result["status"]=="proved" else "open")
    return result


def traversal(program,task):
    if task.guarantee.kind not in ("feasible","optimal"):
        raise ValueError("vector traversal requires a feasibility or optimality contract")
    gen = vector_fold.Generator(program,task)
    code,names,bounds = gen.generate()
    kernel.build(kernel.ROOT)
    kernel.lake(kernel.ROOT,"build","ORProof.StackRefinement","ORProof.Expected").check_returncode()
    status,axioms,log = kernel.audited_module(kernel.ROOT,code,names)
    accepted = status=="accepted"
    goals = []
    for name in names:
        if name.startswith("host_") or "." in name:
            continue
        header = re.search(r"^theorem "+re.escape(name)+r" : (.*?) := ",code,re.M|re.S)
        if not header:
            raise ValueError("missing generated declaration "+name)
        goals.append(dict(kind=name,path=gen.blocks[gen.head].path,proposition=header[1],
                          status="proved" if accepted else "open",
                          key=identity("fold.goal",[task.id,program.id,name,header[1]])))
    return dict(backend="vector_fold",status=status,program_theorem="proved" if accepted else "open",
                goals=goals,target_source=code,axioms=axioms,log="" if accepted else log,
                bindings=dict(inputs=[dict(name=name,projection=value) for name,value in gen.params.items()]),
                step_bounds=bounds,boundary=dict(translation="trusted_python",runtime_refinement="open",
                stack_walk="proved" if accepted else "open",quantifier="all_valid_inputs"))


def prove(program,task,reviewed,previous,spec,*,annotations=None,shared_policy="isolate",math=None,solves=None,revision=None,instance=None,standard=None):
    vector_output = any(isinstance(d.kind,Vector) for d in task.contract.problem.decisions)
    if annotations and vector_output:
        raise ValueError("proof annotations require scalar decisions")
    if solves and (reviewed or vector_output):
        raise ValueError("interval contracts require the scalar composition backend")
    if reviewed:
        return dict(vector.verify(program,task,reviewed),backend="reviewed_vector")
    if vector_output:
        return traversal(program,task)
    # Straight-line and branching programs have no loop head for Paths or loops.
    if annotations or solves or not any(b.op=="while" for b in program.procedures[0].blocks) or any(sum(b.op=="while" for b in proc.blocks)>int(proc.result is None) or
                     any(b.op=="call" and b.args[3] for b in proc.blocks)
                     for proc in program.procedures):
        return composition.prove(program,task,solves,revision,instance,standard,spec,previous,math,shared_policy,annotations)
    try:
        Paths(program,task).generate()
    except Diagnostic as exc:
        if exc.code!="E_ENCODING":
            raise
        try:
            return dict(loops.verify(program,task),backend="loop")
        except Diagnostic as shape:
            # A helper that cannot be inlined still has its own contract obligations.
            if shape.code!="E_ENCODING" or shape.path!="/procedures" or len(program.procedures)<2:
                raise
            return composition.prove(program,task,solves,revision,instance,standard,spec,
                                     previous,math,shared_policy,annotations)
    if previous and modules.bindings(previous)!=(math or {}):
        previous = None
    return dict(path_proof(program,task,previous),bindings=_bindings(program,spec,task))
