"""Select existing universal proof backends from the typed program and contract."""
import re
from .cost import measured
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


def prove(program,task,reviewed,previous,spec):
    if reviewed:
        return dict(vector.verify(program,task,reviewed),backend="reviewed_vector")
    if any(isinstance(d.kind,Vector) for d in task.contract.problem.decisions):
        return traversal(program,task)
    try:
        Paths(program,task).generate()
    except Diagnostic as exc:
        if exc.code!="E_ENCODING":
            raise
        return dict(loops.verify(program,task),backend="loop")
    return dict(path_proof(program,task,previous),bindings=_bindings(program,spec,task))
