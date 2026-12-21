"""Run P4 probes against a disposable candidate tree with its own imports."""
from copy import deepcopy
from dataclasses import replace
from hashlib import sha256
import json
from pathlib import Path
import sys
from time import perf_counter_ns
from unittest.mock import patch


def reject(fn,*args,**kwargs):
    from core.math import Diagnostic
    try:
        fn(*args,**kwargs)
    except Diagnostic as exc:
        return exc.code
    raise ValueError("invalid claim accepted")


def search(pack,tour):
    from core.math import load
    from core.problem import declare
    from core.search.proofs import replay
    from frontends.regions import translate
    jobs = declare(load("examples/two_machines.json")).bind(load("legacy/models/five_jobs.json"))
    empty = declare(load("examples/search/impossible.json")).bind({})
    results = {}
    with patch("core.program.runtime._Machine.execute",side_effect=AssertionError("executed program")):
        for name,instance in (("schedule",jobs),("knapsack",pack),("tsp",tour),("impossible",empty)):
            for mode in ("fast","exact"):
                key = name+"-"+mode
                proof = translate(instance,load("legacy/results/"+key+".json"),close=mode=="exact")
                r = replay(instance,proof)
                results[key] = [r["bounds"],r["conclusion"],r["program_theorem"]]
    ties = declare(load("examples/search/ties.json")).bind({})
    proof = load("examples/search/ties.proof.json")
    optima = replay(ties,proof,goal="all")["optima"]
    proof["steps"][1] = dict(rule="interval",box=[[1,1]])
    return dict(trees=results,ties=optima,closed=reject(replay,ties,proof,goal="all"))


def packing(pack):
    from core.analysis import declare_analysis
    from core.contracts import declare_contract
    from core.math import load
    from core.program import lower,run
    from frontends.program_text import parse
    p = pack.problem
    def task(instance):
        contract = declare_contract(p,load("examples/contracts/decision.json"),[instance])
        return declare_analysis(contract,load("examples/program/pack_analysis.json"))
    results = {}
    for name in ("boxes","knapsack_dp"):
        code = Path("examples/program",name+".orp").read_text(encoding="utf8")
        r = run(lower(p,parse(code)[0]),task(pack),pack)
        results[name] = [r["task"],r["status"],r["exit"]["objective"],r["output"]["point"]["x"]]
    single = p.bind(dict(n=1,capacity=4,w=[2],v=[3]))
    broken = code.replace("previous - w[i]","previous + stride - w[i]")
    bad = run(lower(p,parse(broken)[0]),task(single),single)
    return dict(paths=results,single=run(lower(p,parse(code)[0]),task(single),single)["exit"]["objective"],
                reuse=[bad["diagnostic"]["code"],"output" in bad])


def relaxation(pack):
    from core.math import canonical,load
    from core.search.proofs import replay,bundle
    from core.search.relaxation import derive,verify_step
    step = derive(pack).step(dict(dual=load("examples/lp/pack.witness.json")["dual"]))
    checked = verify_step(pack,step)
    report = replay(pack,bundle(pack,[step],0))
    changed = deepcopy(step)
    changed["mapping"]["lp"]["offset"] = 1
    denied = reject(verify_step,pack,changed)
    del changed["mapping"]["lp"]
    return dict(dual=step["witness"]["dual"],lower=canonical(checked.checked.lower),
                bounds=report["bounds"],point=report["point"],denied=[denied,reject(verify_step,pack,changed)])


def neighborhood(tour):
    from core.contracts import check_exit,declare_contract
    from core.math import load
    from library.two_opt import improve
    host = declare_contract(tour.problem,load("examples/search/two_opt.json"),[tour])
    best = improve(tour,host,load("examples/search/start.json"),lean=False)
    local = load("examples/search/local.json")
    stuck = improve(tour,host,local,lean=False)
    def summary(r):
        return [r["output"]["point"]["t"],r["costs"],r["exit"]["goals"][0]["checked"],
                r["local"],r["global_optimality"]]
    return dict(best=summary(best),local=summary(stuck),
                changed=reject(check_exit,host,tour,dict(best["output"],point=local)))


def transform():
    from core.contracts import declare_contract,check_exit
    from core.math import load
    from core.problem import declare
    from core.transforms import bind,lift,verify
    def read(name):
        return load("examples/transform/"+name+".json")
    original = declare(read("problem")).bind(read("data"))
    plan,end = read("chain"),read("optimal")
    exact = verify(original,plan,end,goal="optimal")
    result = exact["result"]
    host = declare_contract(original.problem,load("examples/contracts/decision.json"),[original])
    out = dict(kind="solution",certificate=exact["certificate"],point=result["point"])
    checked = check_exit(host,original,out)
    approx = lift(bind(original,plan),read("approximate"),goal="loss")
    plan["links"][0]["recovery"] = None
    plan["links"][0]["forward"]["map"] = None
    partial = bind(original,plan)
    lower = lift(partial,end,goal="lower")
    return dict(exact=[result["bounds"],result["point"],[p["objective"] for p in result["path"]],
                       checked["conclusion"]],loss=[approx["bounds"],approx["normalized_loss"]],
                partial=[lower["bounds"],lower["point"],lower["conclusions"]],
                blocked=[reject(partial.obligations,k) for k in ("optimal","equivalent","loss")])


def backend():
    from core.backends import RAW,audit,scope,solve
    from core.math import load
    from core.problem import declare
    from core.search.relaxation import derive
    flow = declare(load("examples/backend/flow.json")).bind(load("examples/backend/network.json"))
    def observe(instance,raw):
        r = audit(instance,raw)
        return [raw["status"],r["certificate"]["response"]==raw,r["point"],r["conclusion"],r["bounds"]]
    p = declare(dict(schema="orproof.problem.v1",params={},decisions=dict(x=dict(type="Int",domain=[-2,3])),
                     assumptions=[],constraints=[["<=",["*",1000000,"x"],999999]],
                     direction="maximize",objective="x")).bind({})
    raw = dict(schema=RAW,scope=scope(derive(p),"cost"),backend=dict(name="probe",version="1"),
               status="optimal",precision="exact",scale=1,tolerance={"rat":[1,1000000]},
               values=[{"rat":[2999999,1000000]}],objective=None,bound=99,dual=None,details={})
    r = audit(p,raw)
    recovery = r["recovery"]
    return dict(solver=observe(flow,solve(flow)),fractional=observe(flow,load("examples/backend/fractional.json")),
                rejected=[recovery["candidate"],recovery["before"]["maximum"],recovery["after"]["maximum"],
                          recovery["status"],r["conclusion"],r["point"],r["objective"]],
                interval=observe(p,dict(raw,precision="interval",values=[[2,3]],bound=[99,99])))


def allocation():
    from core.knowledge import Catalog
    from core.math import elaborate,load
    from frontends.reformulate import EXAMPLES
    from library.allocation.data import snapshot
    from library.allocation.discovery import LIBRARY
    from library.allocation.model import enumerate_allocations
    from library.allocation.rewrite import construct
    from library.allocation.structure import analyze,source
    s = snapshot(load(EXAMPLES/"task.json"),"repair2")
    catalog = Catalog(load(LIBRARY))
    times = {}
    def timed(name,func,*args):
        start = perf_counter_ns()
        result = func(*args)
        times[name] = perf_counter_ns()-start
        return result
    root = timed("source",source,s)
    shape = analyze(s,root)
    p = root.instance.problem
    extra = elaborate(["<=",["+",["at","x",0],["at","x",7]],1],
                      {"x":p.decisions[0].kind},p.constraints[0].path)
    changed = replace(root,instance=replace(root.instance,problem=replace(p,constraints=(extra,*p.constraints[1:]))))
    direct = timed("direct",enumerate_allocations,root)
    routes = {}
    for name,restriction in (("unit_flow",None),("omit_deadlines",None),("restrict_routes",3)):
        plan = timed(name+"/model",construct,s,root,None,name,restriction)
        cert = timed(name+"/solve",plan.propose,catalog)
        r = timed(name+"/check",plan.replay,catalog,cert)
        routes[name] = [r["original_status"],r["lower"],r["upper"]]
    return dict(shape=[shape[k] for k in ("variables","constraints","nonzeros","unmatched")],
                changed=reject(analyze,s,changed),misuse=reject(plan.form.require_transfer,"lower"),
                direct=[direct["score"],direct["candidates"],direct["feasible_count"]],routes=routes,ns=times)


def linear():
    from core.program import lower
    from frontends.analysis import inputs
    from frontends.program_text import parse
    from library.performance import analysis_model
    task,_ = inputs("examples/two_machines.json","examples/analysis/b01.json","examples/analysis/offline.json",[])
    text = Path("examples/program/move_first.orp").read_text(encoding="utf8")
    program = lower(task.contract.problem,parse(text)[0])
    model = analysis_model(program,task)
    cert = model.propose()
    damaged = deepcopy(cert)
    damaged["bounds"]["small"]["multipliers"]["work"] = 0
    return dict(certificate=sha256(json.dumps(cert,sort_keys=True).encode()).hexdigest(),
                denied=reject(model.check,damaged))


def main():
    sys.path.insert(0,str(Path.cwd()))
    from core.math import load
    from core.problem import declare
    pack = declare(load("examples/knapsack.json")).bind(load("examples/items.json"))
    tour = declare(load("examples/search/tour.json")).bind(load("examples/search/distances.json"))
    print(json.dumps(dict(search=search(pack,tour),pack=packing(pack),lp=relaxation(pack),
                          tour=neighborhood(tour),chain=transform(),backend=backend(),allocation=allocation(),
                          linear=linear())))


if __name__=="__main__":
    main()
