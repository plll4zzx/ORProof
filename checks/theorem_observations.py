"""Rebuild proof obligations in an isolated snapshot. No code comes from a receipt."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import json
import subprocess
import sys
from unittest.mock import patch


def refused(fn,*args):
    from core.math import Diagnostic
    try:
        fn(*args)
    except Diagnostic as exc:
        return [exc.code,exc.path]
    raise ValueError("accepted a mutated proof")


def instance_paths():
    from core.math import load
    from formal.instances import Session
    from library.instances import revise
    data = {name:load("examples/"+path+".json") for name,path in
            dict(orders="production/task",depots="warehouse",metric="structures/distance",
                 line="structures/line",shorten="structures/shortcut").items()}
    session = Session()
    base = load("examples/proofs/base.json")
    removed = load("examples/proofs/withdraw.json")
    initial = revise(session,base,data)
    revoked = revise(session,removed,data)
    cold = revise(Session(),removed,data,cold=True)
    restored = revise(session,base,data)
    data["depots"]["requests"]["West"] += 2
    data["depots"]["regular"]["Depot"] += 2
    updated = revise(session,base,data)
    base["goals"]["warehouse"]["withhold"] = ["regular_capacity"]
    missing = revise(session,base,data)
    warehouse = "apply/warehouse/reserve_floor@1"
    def info(row):
        return {k:sorted(row["work"][k]) for k in ("checked","blocked","reused")}
    return dict(initial=[initial["status"],info(initial)],
                revoked=[revoked["status"],info(revoked),revoked["goals"]["factory"]["status"],
                         revoked["goals"]["warehouse"]["selected"]],
                cold=[cold[k]==revoked[k] for k in ("goals","nodes")],
                restored=[restored["status"],info(restored)],
                changed=[initial["goals"]["warehouse"]["id"]!=updated["goals"]["warehouse"]["id"],
                         info(updated),updated["nodes"][warehouse]["statement"]["claim"]["reserve_lower"]],
                missing=[missing["goals"]["warehouse"]["status"],info(missing),
                         missing["nodes"][warehouse]["statement"]["binding"]["outstanding"][0][0]])


def region_replay(problem):
    from core.math import load
    from core.contracts import check_exit,declare_contract
    from core.search.proofs import replay
    from frontends.regions import combine,translate
    jobs = problem.bind(load("legacy/models/five_jobs.json"))
    contract = declare_contract(problem,load("examples/contracts/decision.json"),[jobs])
    with patch("core.contracts.check.decision_domain",side_effect=AssertionError("enumeration")), \
         patch("core.program.runtime._Machine.execute",side_effect=AssertionError("search")):
        first = translate(jobs,load("legacy/results/schedule-fast.json"))
        middle = combine(jobs,first,average="m")
        final = combine(jobs,middle,legacy_point=load("legacy/models/schedule.point.json"),close=True)
        rows = [replay(jobs,proof) for proof in (first,middle,final)]
        value = dict(kind="solution",point=rows[-1]["point"],certificate=final)
        exit_ = check_exit(contract,jobs,value,limit=1)
        wrong = problem.bind(dict(n=5,p=[3,3,2,2,3]))
        return dict(bounds=[r["bounds"] for r in rows],point=value["point"],objective=exit_["objective"],
                    wrong=refused(replay,wrong,final),substitution=refused(
                        check_exit,contract,jobs,dict(value,point={"m":[0,1,0,1,0]})))


def graph_and_export(task,program,changed):
    from formal import loops,refinement
    from formal.kernel import check_module,ROOT
    from library import move_export,move_first

    graph,_ = move_first.generate(program,task)
    failures = {}
    for name in ("permutationOK","ledgerOK","monotoneOK","firstOK","workOK","capacityOK"):
        bad = deepcopy(graph)
        bad["nodes"] = [n for n in bad["nodes"] if n["name"]!=name]
        failures[name] = refused(move_first.verify,program,task,bad)
    for key,value in (("dependencies",[graph["root"]]),("status","proved"),("formula","True")):
        bad = deepcopy(graph)
        bad["nodes"][0][key] = value
        failures[key] = refused(move_first.verify,program,task,bad)
    failures["program"] = refused(move_first.verify,changed,task,graph)
    with patch.object(loops,"build",side_effect=subprocess.TimeoutExpired("lake",1)):
        timed = move_first.verify(program,task,graph)
    old = refinement.inspect(move_export,program,task,instances=[dict(n=3,p=[4,4,4])])
    supplied = (old["export"]["source"]+"\n-- edited artifact\n").encode()
    with patch.object(refinement,"check_module",side_effect=AssertionError("replacement executed")):
        new = refinement.inspect(move_export,program,task,supplied=supplied,saved=old)
    audit = {}
    for key,source in (("external","axiom untrusted : False\ntheorem probe : False := untrusted"),
                       ("placeholder","theorem probe : False := by sorry")):
        status,deps,_ = check_module(ROOT,"import ORProof.Audit\n"+source+"\nrun_cmd ORProof.audit "+
                                     chr(96)+"probe\n",["probe"])
        audit[key] = [status,deps.get("probe")]
    return dict(refusals=failures,timeout=[timed["status"],timed["reason"],timed["program_theorem"]],
                export=[old["status"],old["proof"]["program_theorem"],old["export"]["refinement"],
                        old["export"]["binary_refinement"],old["python"]["refinement"],
                        old["samples"][0]["comparison"]],
                replacement=[new["status"],old["proof"]==new["proof"],new["export"]["refinement"],
                             old["export"]["id"]!=new["export"]["id"],new["python"]["refinement"]],
                audit=audit)


def changed_subjects(task,program,model,cert):
    from core.analysis import declare_analysis
    from core.analysis.linear import Row
    from core.contracts import declare_contract
    from core.math import load
    from core.problem import declare
    from core.program import lower
    from frontends.program_text import parse
    from library.performance import analysis_model
    problem = task.contract.problem
    config = load("examples/analysis/offline.json")
    base = load("examples/analysis/b01.json")
    fixed = declare_analysis(declare_contract(problem,dict(base,actions="fixed")),config)
    restricted = declare(dict(load("examples/two_machines.json"),assumptions=[["<",0,"n"]]))
    local = declare_analysis(declare_contract(restricted,base),config)
    revised = deepcopy(base)
    revised["guarantees"][0]["bound"] = 1
    other = declare_analysis(declare_contract(problem,revised),config)
    targets = [task.bind_subject(program.id),fixed.bind_subject(program.id,"low"),
               fixed.bind_subject(program.id,"high"),local.bind_subject(program.id),other.bind_subject(program.id)]
    text = Path("examples/program/move_first.orp").read_text(encoding="utf8")
    no_exit = lower(problem,parse(text.replace("  if n == 0\n    return m = plan\n",""))[0])
    region = model.refine("small",Row.make("pair",dict(base=2,q=1,z=-2),0,dict(rule="add")),
                          dict(left=1,right=1,work=1))
    return dict(goals=[dict(task=t.task.id,selector=t.selector,id=t.id,goals=t.goals()) for t in targets],
                early=refused(analysis_model,no_exit,task),region=refused(region.check,cert),
                reference=refused(analysis_model(program,other).check,cert),
                invalid_origin=refused(Row.make,"pair",dict(base=2,q=1,z=-2),0,{}))


def linear_bounds(task,program,mutant):
    from core.math import load
    from frontends.bounds import verify
    from library.performance import analysis_model
    from library.schedule_model import Model
    from library.concretize import inspect_point,concretize,replay_witness
    model = analysis_model(program,task)
    cert = model.propose()
    denials = {}
    with patch.object(Model,"propose",side_effect=AssertionError("generator invoked during replay")):
        checked = verify(program,task,cert)
        for field in ("multiplier","orientation","normalization","origin","empty"):
            bad = deepcopy(cert)
            small = bad["bounds"]["small"]
            branch = small["branch"]
            if field=="multiplier":
                small["multipliers"]["work"] = 0
            elif field=="orientation":
                branch["orientation"] = "reversed"
            elif field=="normalization":
                branch["goal"]["terms"]["base"] = {"rat":[8,1]}
                branch["goal"]["terms"]["z"] = {"rat":[-6,1]}
            elif field=="origin":
                del branch["rows"][3]["origin"]["origins"]
            else:
                del bad["bounds"]["empty"]
            denials[field] = refused(verify,program,task,bad)
    other = analysis_model(mutant,task)
    denials["threshold"] = refused(other.check,cert)
    suspect = load("examples/analysis/suspect.json")
    abstract = inspect_point(other,suspect)
    limited = concretize(mutant,task,suspect,fuel=1)
    witness = concretize(mutant,task,suspect)
    saved = witness["certificate"]
    with patch("library.concretize.explore",side_effect=AssertionError("search on replay")):
        replayed = replay_witness(mutant,task,saved)
        denials["witness"] = refused(replay_witness,program,task,saved)
    return dict(certificate=cert,changes=changed_subjects(task,program,model,cert),
                subject={k:model.subject[k] for k in
                 ("normalization","direction","violation","reference","program","task","domain")},
                result=[checked["status"],checked["program_upper"],checked["tightness"]],
                denials=denials,abstract=[abstract["abstract_gap"],abstract["counterexample"],
                                         limited["status"],limited["counterexample"]],
                witness=[witness["counterexample"],witness["family"],replayed==witness,
                         saved["inputs"],saved["execution"]["actions"],saved["violation"]])


def proof(task,program,changed):
    from core.program import explore
    from formal.kernel import ROOT,check_module
    from library.performance import verify
    problem = task.contract.problem
    instance = problem.bind(dict(n=3,p=[2,2,2]))
    result = verify(program,task,instance)
    if result["status"]!="kernel_tight_checked":
        raise ValueError("tight proof incomplete "+result["status"])
    cert = result["certificate"]
    upper,floor,link = (result[k] for k in ("upper_proof","lower_proof","combination"))
    source = upper["target_source"]+link["appendix"]
    names = [n["name"] for n in cert["upper"]["nodes"]]+link["declarations"]
    status,deps,log = check_module(ROOT,source,names)
    if status!="accepted" or deps!=link["axioms"]:
        raise ValueError("independent module replay failed "+log[-300:])
    denials = {}
    for k in ("selector","reference","algorithm_class"):
        bad = deepcopy(cert)
        bad["upper"]["scope"][k] = "other"
        denials[k] = refused(verify,program,task,instance,bad)
    bad = deepcopy(cert)
    bad["upper"]["scope"]["paths"].pop(0)
    denials["path"] = refused(verify,program,task,instance,bad)
    denials["program"] = refused(verify,changed,task,instance,cert)
    denials["limit"] = refused(verify,program,task,instance,
                               dict(cert,lower=dict(cert["lower"],attainment="limit")))
    samples = []
    for jobs in ([],[0]*3,[2]*3,[1,1,1,4],[3,2,3,1],[2**80]):
        test = problem.bind(dict(n=len(jobs),p=jobs))
        r = explore(program,task,test)
        samples.append([jobs,r["status"],[[e["actions"],e["output"]["point"]["m"],e["exit"]["objective"]]
                                         for e in r["executions"]]])
    return dict(status=result["status"],coverage=[result[k] for k in
                ("coverage","domination","zero_reference","membership","tightness")],
                upper=result["program_upper"],lower=result["class_lower"],worst=result["worst_case"],
                floor=[floor["scope"],floor["comparison"]["checked"]],trust=upper["trust"],
                toolchain=upper["toolchain"],graph=cert["upper"],source=upper["target_source"],
                appendix=link["appendix"],digest=link["target_sha256"],axioms=deps,denials=denials,
                samples=samples,bindings=dict(program=program.id,task=task.id,contract=task.contract.id,
                                           reference=task.reference_id,instance=instance.id))


def collect():
    from frontends.analysis import inputs
    from frontends.program_text import parse
    from core.program import lower
    task,_ = inputs("examples/two_machines.json","examples/analysis/b01.json","examples/analysis/offline.json",[])
    p = task.contract.problem
    text = Path("examples/program/move_first.orp").read_text(encoding="utf8")
    program = lower(p,parse(text)[0])
    changed = lower(p,parse(text.replace("prefer machine","prefer 0"))[0])
    mutant = lower(p,parse(text.replace("2 * bound","3 * bound"))[0])
    return dict(proof=proof(task,program,changed),graph=graph_and_export(task,program,changed),
                five=region_replay(p),paths=instance_paths(),linear=linear_bounds(task,program,mutant),
                program_sha256=sha256(text.encode()).hexdigest())


if __name__=="__main__":
    sys.path.insert(0,str(Path.cwd()))
    print(json.dumps(collect(),allow_nan=False))
