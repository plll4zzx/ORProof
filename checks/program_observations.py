"""Exercise frozen programs from a separate process using only candidate APIs."""
from copy import deepcopy
import json
from pathlib import Path
import sys


def reject(fn,*args):
    from core.math import Diagnostic
    try:
        fn(*args)
    except Diagnostic as e:
        return [e.code,e.path]
    raise ValueError("mutation was accepted")


def program(name):
    return Path("examples/program",name+".orp").read_text(encoding="utf8")


def scheduling():
    from core.analysis import declare_analysis
    from core.contracts import declare_contract
    from core.math import load
    from core.problem import declare
    from core.program import compare_prefixes,explore,lower,replay,run
    from frontends.program_text import parse

    problem = declare(load("examples/two_machines.json"))

    def task(mode="all",mode_file="offline"):
        contract = declare_contract(problem,dict(load("examples/analysis/b01.json"),actions=mode))
        return declare_analysis(contract,load("examples/analysis/"+mode_file+".json"))

    def jobs(*values):
        return problem.bind(dict(n=len(values),p=values))

    def compile_text(text):
        return lower(problem,parse(text)[0])

    def simple(body):
        return compile_text("program v1\nalgorithm Check() implements host\n  state plan = fill(n, 0)\n"
                            +"".join("  "+line+"\n" for line in body.splitlines())+"  return m = plan\n")

    host,fixed,pair = task(),task("fixed"),jobs(3,3)
    text = program("greedy")
    greedy = compile_text(text)
    same = lower(problem,load("examples/program/greedy.json"))
    empty = run(greedy,host,jobs())
    truncated = parse(text)[0]
    truncated["body"].pop()
    before = "state k = 0\nupdate plan[0] = 1\n"
    swap = run(simple(before+"update plan[1] = plan[k], k = 1, plan[k] = plan[1]"),host,pair)
    conflict = run(simple(before+"update plan[k] = 0, plan[0] = 1"),host,pair)
    selector = simple("state k = 0\nchoose k in range(2) where true prefer 1 - k\nupdate plan[1] = k")
    branches,one = explore(selector,host,pair),explore(selector,fixed,pair)
    blocked = simple("if n == 2\n  ?choice")
    goal, = [g for g in blocked.obligations(host) if g.get("hole")]
    actions = []
    for extra in ("","\nelse\n  while true invariant true decreases 1\n    update k = k"):
        bad = simple("state k = 0\nchoose k in range(2) where false"+extra)
        actions.append(run(bad,host,pair)["diagnostic"]["code"])
    fail_rank = run(compile_text(text.replace("decreases n - i","decreases n")),host,pair)
    online = task("fixed","stream")
    hidden = simple("state k = 0\nchoose k in range(2) where true prefer p[k]")
    forbidden = run(hidden,task("fixed","online"),pair,arrived={"p":1})
    dispatch = compile_text(program("online"))
    left,right = jobs(4,1,3,2),jobs(4,1,3,20)
    prefix = compare_prefixes(dispatch,online,left,right)
    oracle = program("online_oracle")
    leaks = []
    for query in ("memo","query"):
        src = oracle.replace("memo machine",query+" machine").replace("load[0], load[1]","p[i + 1], load[1]")
        result = run(compile_text(src),online,left)
        leaks.append([result["diagnostic"]["code"],result["counts"]["solver_calls"],result["commitments"]])
    early = oracle.replace("phase query","phase preprocess")
    calls = []
    for op in ("memo","query"):
        code = compile_text(early.replace("memo machine",op+" machine"))
        instance = jobs(0,0,0,0)
        observed = run(code,online,instance)
        calls.append([observed["counts"]["solver_calls"],observed["cost"]["phases"]["preprocess"]["solver_calls"],
                      observed["output"]["point"],replay(code,online,instance,observed)==observed])
    return dict(same=[greedy.id==same.id,greedy.obligations(host)==same.obligations(host)],
                undefined=reject(simple,"let x = undefinedData"),
                hidden=forbidden["diagnostic"]["code"],
                early=[step["op"] for step in empty["trace"]],missing=reject(lower,problem,truncated),
                parallel=swap["output"]["point"],conflict=[conflict["diagnostic"]["code"],"output" in conflict],
                all_paths=[branches["status"],branches["coverage"],
                           [[r["actions"],r["status"]] for r in branches["executions"]]],
                fixed=[one["status"],len(one["executions"])],no_action=actions,
                rank=[fail_rank["diagnostic"]["code"],fail_rank["diagnostic"]["path"]],
                hole=[goal["status"],run(blocked,host,jobs())["status"],
                      run(blocked,host,pair)["diagnostic"]["path"]==goal["path"]],
                prefix=[prefix["status"],prefix["common"],prefix["history_counts"],prefix["family"]],
                charges=calls,leaks=leaks)


def packing():
    from core.analysis import declare_analysis
    from core.contracts import check_exit,declare_contract
    from core.math import load
    from core.problem import declare
    from core.program import lower,profile,replay,run
    from core.program.cost import input_size
    from core.search.neighborhood import scan,verify
    from frontends.program_text import parse
    from library.two_opt import MOVES

    problem = declare(load("examples/knapsack.json"))
    config = load("examples/program/pack_analysis.json")
    base = load("examples/contracts/decision.json")
    pack = problem.bind(load("examples/items.json"))
    def host(instance,steps=None):
        spec = base if steps is None else dict(base,steps=steps,stop="bounded")
        return declare_analysis(declare_contract(problem,spec,[instance]),config)

    task = host(pack)
    code = {name:lower(problem,parse(program(name))[0]) for name in ("knapsack","knapsack_dp","boxes")}
    results = {}
    for name,algo in code.items():
        measured = profile(algo,task,pack)
        r = measured["execution"]
        results[name] = dict(task=r["task"],status=r["status"],objective=r["exit"]["objective"],
                             answer=r["output"]["point"],replayed=replay(algo,task,pack,r)==r,
                             solver_calls=r["counts"]["solver_calls"],wall_ns=measured["wall_ns"],
                             complexity=r["cost"]["complexity"])
    data = parse(program("knapsack"))[0]
    data["procedures"][0]["decreases"] = None
    invalid = reject(lower,problem,data)
    limited = host(pack,100)
    partial = run(code["boxes"],limited,pack)
    damaged = deepcopy(partial["output"])
    next(e for e in damaged["certificate"]["events"] if e["op"]=="split")["children"].pop()
    branch = reject(check_exit,limited.contract,pack,damaged)
    forged = deepcopy(partial["output"])
    forged["certificate"]["frontier"].pop()
    missing = reject(check_exit,limited.contract,pack,forged)
    forged = deepcopy(partial["output"])
    forged.update(kind="solution",point=forged["certificate"]["incumbent"])
    finished = reject(check_exit,limited.contract,pack,forged)
    costs = []
    for c in (0,2,7,16,31,64):
        item = problem.bind(dict(n=2,w=[2,5],v=[5,7],capacity=c))
        r = run(code["knapsack_dp"],host(item),item)
        binary,unary = [input_size(item,enc)["by_parameter"]["capacity"] for enc in ("binary","unary")]
        costs.append([c,binary,unary,r["cost"]["phases"]["compute"]["vector_updates"],r["exit"]["objective"]])
    capped = deepcopy(config)
    capped["computation"]["cost_units"].append("vector_updates")
    capped["computation"]["limits"]["vector_updates"] = 54
    budgeted = declare_analysis(task.contract,capped)
    excess = []
    for phase in ("compute","preprocess"):
        text = program("knapsack_dp").replace("phase compute","phase "+phase)
        attempt = run(lower(problem,parse(text)[0]),budgeted,pack)
        excess.append([attempt["diagnostic"]["code"],attempt["counts"]["vector_updates"],"output" in attempt])
    tour = declare(load("examples/search/tour.json")).bind(load("examples/search/distances.json"))
    point = load("examples/search/local.json")
    contract = declare_contract(tour.problem,load("examples/search/two_opt.json"),[tour])
    sample = scan(tour,point,MOVES,[[1,2]])
    status = verify(tour,point,MOVES,sample,require_complete=False)["local"]
    denied = reject(check_exit,contract,tour,dict(kind="solution",point=point,certificate=sample))
    return dict(programs=results,missing_rank=invalid,
                cutoff=[partial["status"],partial["exit"]["bounds"],partial["exit"]["frontier_size"]],
                frontier=[missing,finished],branch=branch,costs=costs,excess=excess,sample=[status,denied])


if __name__=="__main__":
    sys.path.insert(0,str(Path.cwd()))
    print(json.dumps(dict(schedule=scheduling(),pack=packing()),allow_nan=False))
