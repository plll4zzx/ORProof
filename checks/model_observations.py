"""Isolated probes. This file runs with the frozen candidate as working directory."""
from pathlib import Path
import json
import sys


def denied(fn,*args):
    from core.math import Diagnostic
    try:
        fn(*args)
    except Diagnostic as exc:
        return [exc.code,exc.path]
    raise ValueError("invalid input accepted")


def terms():
    from core.math import Vector, elaborate, loads, substitute
    from core.problem import declare
    from frontends import bind

    def pair(a,b):
        return elaborate(["sum",a,4,["sum",b,2,["-",a,b]]],{})
    u,v,w = pair("a","b"),pair("i","j"),pair("i","i")
    term = elaborate(["sum","i",3,"x"],{"x":"Nat"})
    escaped = elaborate(["sum","i",2,"i"],{}).args[1]
    op = elaborate(["at","x",0],{"x":Vector(0,"Nat")})
    source = json.loads(Path("examples/two_machines.json").read_bytes())
    problem = declare(source)
    before = problem.id
    data = dict(n=2,p=[5,7])
    first = problem.bind(data)
    second = problem.bind(dict(n=4,p=[2,4,6,8]))
    source["direction"] = "maximize"
    data["p"][0] = 99
    return dict(alpha=[u.id==v.id,u.id!=w.id,u.evaluate({}),v.evaluate({}),w.evaluate({})],
                capture=denied(substitute,term,"x",escaped),
                number=denied(loads,'{"v":[0.125]}'),duplicate=denied(loads,'{"v":{"x":1,"x":2}}'),
                independent=substitute(term,"x",elaborate("i",{"i":"Nat"})).evaluate({"i":7}),
                models=[before==problem.id,first.problem is second.problem,first.id!=second.id,
                        first.evaluate({"m":[0,1]}).objective,second.evaluate({"m":[1,0,0,1]}).objective,
                        problem.objective.args[0].op],
                shape=denied(problem.bind,dict(n=4,p=[1,2])),
                empty=[elaborate(["sum","i",0,"i"],{}).evaluate({}),
                       elaborate(["maximum","i",0,"i",7],{}).evaluate({})],
                index=denied(op.evaluate,dict(x=())),zero=denied(elaborate(["ceil_div",2,0],{}).evaluate,{}),
                legacy=denied(bind,Path("legacy/models/tsp.orp"),{},"legacy.v04"))


def contracts():
    from core.math import load
    from core.problem import declare
    from core.program import lower,run
    from core.contracts import declare_contract,check_preconditions,check_exit
    from core.analysis import declare_analysis,compare,assess_point,replay_class_lower,class_lower
    from frontends.contract import inspect

    p = declare(load("examples/two_machines.json"))
    pack = declare(load("examples/knapsack.json"))
    base = load("examples/contracts/decision.json")
    config = load("examples/analysis/offline.json")

    def jobs(*values):
        return p.bind(dict(n=len(values),p=values))

    def exit_status(instance,point,*goals):
        host = declare_contract(instance.problem,dict(base,stop="solution",guarantees=list(goals)),
                                [instance])
        return check_exit(host,instance,dict(kind="solution",point=point))

    hosts = [declare_analysis(declare_contract(p,load(f"examples/analysis/{n}.json")),config)
             for n in ("half","b01","optimum")]
    a,b = jobs(2,2,2), jobs(4,1)
    c = declare_contract(p,dict(base,scope="finite"),[a,b])
    bad = check_preconditions(c,[["<","n",3]])
    valid = check_preconditions(c,[["<",0,"n"]])
    counter = jobs(1,1,2)
    removed = load("examples/program/greedy.json")
    original = lower(p,removed)
    removed["procedures"][0]["ensures"] = []
    revised = lower(p,removed)
    checks = []
    for program in (original,revised):
        goals = [g["path"] for g in program.obligations(hosts[1])
                 if g["kind"]=="exit_contract" and g["procedure"]=="Greedy"]
        r = run(program,hosts[1],counter)
        checks.append([goals,r["exit"]["contract"]==hosts[1].contract.id,r["status"]])
    violation = assess_point(hosts[1],counter,{"m":[0,1,0]})
    claim = class_lower(hosts[1],counter)
    ratio = dict(kind="ratio",amount=2,reference="optimum")
    neg = pack.bind(dict(n=1,w=[1],v=[-2],capacity=1))
    local = exit_status(pack.bind(load("examples/items.json")),{"x":[0,0,0,0,1]},
                        *[dict(kind="local",hamming=k) for k in (1,4)])
    # 4+12 falls to 6+6, yet the first instance gets worse.
    inputs = [dict(n=3,p=[2]*3),dict(n=4,p=[3]*4)]
    baseline = dict(kind="nonworse",version="ref",points=[{"m":[1,0,0]},{"m":[0]*4}])
    answer = [{"kind":"solution","point":{"m":m}} for m in ([1,1,1],[0,0,1,1])]
    per_case = inspect(p,dict(base,scope="finite",stop="solution",guarantees=[baseline]),inputs,answer,[])
    return dict(preconditions=[valid["status"],bad["status"],bad["goals"][0]["instance"]==a.id],
                programs=[original.id!=revised.id,*checks],
                references=[[str(compare(t,x).benchmark) for t in hosts] for x in (a,b)],
                identities=[len({getattr(t,key) for t in hosts}) for key in ("id","reference_id")],
                class_check=[violation["status"],violation["scope"],claim["lower"],claim["tightness"]],
                class_error=denied(replay_class_lower,hosts[1],counter,violation),
                zero=exit_status(jobs(),{"m":[]},ratio)["status"],
                negative=exit_status(neg,{"x":[0]},ratio)["status"],
                additive=exit_status(neg,{"x":[1]},dict(kind="additive",amount=2,reference="optimum"))["status"],
                local=[g["status"] for g in local["goals"]],
                individual=[per_case["status"],*[x["status"] for x in per_case["exits"]]])


def allocation():
    from core.knowledge import Catalog
    from core.math import load
    from frontends.knowledge import LIBRARY,capacity_query,network_query
    from frontends.production import analyze
    from library.allocation.data import snapshot
    from library.allocation.model import formulate
    from library.capacity import Capacity

    raw = load("examples/production/task.json")
    s = snapshot(raw,"repair2")
    forms,exact,relaxed = formulate(s)
    catalog = Catalog(load(LIBRARY))
    network = network_query(catalog,exact,replay=True)
    sel = Capacity.from_snapshot(s).select(["H"])
    matches = catalog.search(sel.facts(),sel.goal())
    verified = capacity_query(catalog,sel,replay=True)["replay"]
    past = analyze(raw,"late")["no_deadline"]
    return dict(forms={name:[f.relation,list(f.objective_map)] for name,f in forms.items()},
                links={name:{k:[v["rule"]["source"],v["treatment"]] for k,v in f.trace()["rules"].items()}
                       for name,f in forms.items()},
                roots=len({f.root.id for f in forms.values()}),
                transfer=denied(relaxed.form.require_transfer,"optimal"),
                loss=[past["lower"],past["original_status"],past["recovery"]["failed_rules"]],
                forward=[[row["entry"],row["status"]] for row in network["matches"]],
                solved=network["replay"]["result"]["lower"],
                wrong=catalog.search(network["facts"],["solve",exact.network.id,"maximize"]),
                reverse={entry["entry"]:entry["status"] for entry in matches},
                kernel=[verified["status"],verified["reserve_lower"],verified["selection"]==sel.id])


def structures(source):
    from core.math import load
    from core.math.structure import declare_rule,declare_structure
    from core.analysis.scopes import inspect_scope
    from formal.kernel import ROOT,build,check_module
    from formal.structures import check_rule
    toolchain = build(ROOT)
    names = ["chainOrder","chainInfimum","chainFeasibleUnattained","chainInfeasible"]
    status,axioms,log = check_module(ROOT,source,names)
    if status!="accepted":
        raise ValueError(log[-500:])
    false = source+"\ntheorem falseOpt : chainProblem.HasOptimum true := by\n  exact chainFeasibleUnattained.1\nrun_cmd ORProof.audit " + chr(96) + "falseOpt\n"
    refused,_,diagnostic = check_module(ROOT,false,names+["falseOpt"])
    spec = load("examples/structures/distance.json")
    law = load("examples/structures/shortcut.json")
    line = load("examples/structures/line.json")
    full = declare_structure(spec)
    weaker = declare_structure(dict(spec,laws={}))
    rule = declare_rule(full,law)
    good = check_rule(rule,full.bind(line))
    bad = check_rule(rule,full.bind(load("examples/structures/violating.json")))
    model = load("examples/scopes/inventory.json")
    policies = load("examples/scopes/inventory-candidate.json")
    front = inspect_scope(model,policies)["result"]["front"]
    model["model"]["request"] = "efficient_point"
    model["model"]["objectives"][1]["direction"] = "maximize"
    dominated = denied(inspect_scope,model,dict(policies=[policies["policies"][-1]]))
    return dict(version=toolchain,order=status,axioms=axioms,
                false_optimum=[refused,"type mismatch" in diagnostic],
                triangle=[weaker.bind(line).call("distance",0,2),good["status"],
                          good["capabilities"]["theorem_is_program"],bad["status"]],
                missing=denied(declare_rule,weaker,law),pareto=[r["value"] for r in front],dominated=dominated)


if __name__=="__main__":
    sys.path.insert(0,str(Path.cwd()))
    from tests.differential.replay import run
    result = dict(terms=terms(),contracts=contracts(),allocation=allocation(),
                  structures=structures(Path(sys.argv[1]).read_text(encoding="utf8")),baseline=run())
    print(json.dumps(result,allow_nan=False))
