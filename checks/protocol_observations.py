"""Exercise an agent's public edits, cold audit, and two JSON-only clients."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys


def edit():
    from core.agent import SCHEMA,Workspace
    from core.math import load
    from frontends.analysis import inputs
    from library.schedule_search import schedule_space
    task,_ = inputs("examples/two_machines.json","examples/analysis/b01.json","examples/analysis/offline.json",[])
    space = schedule_space(task,load("examples/program/greedy.json"))
    workspace = Workspace(space)
    def call(op,**params):
        return workspace.handle(dict(schema=SCHEMA,op=op,**params))
    start = call("inspect")
    patch = load("examples/synthesis/scan.patch.json")
    def refuse(state,proposal):
        result = call("apply",cursor=state["cursor"],patch=proposal)
        after = call("inspect")
        return [result["status"],result["result"]["diagnostic"]["code"],
                all(after[k]==state[k]==result[k] for k in ("head","cursor","remaining"))]
    denied = {}
    for site in ("contract","assumptions","rules","trust","reference","budget","evaluation"):
        edits = [dict(op="fill",node="preference",expression=0),dict(op="fill",node=site,body=[])]
        denied[site] = refuse(start,dict(patch,edits=edits))
    child = call("apply",cursor=start["cursor"],patch=patch)
    stale = refuse(child,patch)
    goal = next(g for g in child["result"]["goals"] if g["kind"]=="score_domain")
    info = call("explain",revision=child["head"],goal=goal["id"])["result"]
    restored = call("undo",cursor=child["cursor"],task=child["task"],base=child["head"])
    return dict(denied=denied,stale=stale,explain=[info["editable"],info["goal"]["source"]],
                change=[child["status"],child["head"]!=start["head"],child["result"]["program_theorem"],
                        restored["status"],restored["head"]==start["head"],restored["cursor"]!=start["cursor"]])


def incremental():
    from core.agent_worker import bind
    from core.math import load
    from core.recheck import Review
    from core.synthesis.inspection import score_space
    from formal.incremental import Modules
    from frontends.program_text import parse
    spec = dict(problem=load("examples/step_capacity.json"),contract=load("examples/contracts/family_optimal.json"),
                analysis=load("examples/analysis/increments.json"),data=[dict(capacity=4)])
    raw = parse(Path("examples/program/increments.orp").read_text(encoding="utf8"))[0]
    def space(data):
        task,_ = bind(data)
        return score_space(task,raw)
    s = space(spec)
    baseline = Review(spec,Modules())
    first = baseline.check(s.task,s.seed,[],{})
    patch = dict(load("examples/synthesis/scan.patch.json"),task=s.task.id,base=s.seed.id,
                 edits=[dict(op="fill",node="score.3",expression=["-",2,"delta"])])
    child = s.apply(s.seed,patch)
    changed = deepcopy(baseline).check(s.task,child,[],dict(mode="audit"))
    a,b = first["proof"],changed["proof"]
    invalidations = {}
    for name in ("direction","trust","rule"):
        other = deepcopy(spec)
        rules = []
        if name=="direction":
            other["problem"]["direction"] = "minimize"
        elif name=="trust":
            other["analysis"]["trust"] = "exact_finite"
        else:
            rules = [dict(name="test",version="2")]
        new = space(other)
        engine = deepcopy(baseline)
        engine.spec = other
        result = engine.check(new.task,new.seed,rules,dict(mode="audit"))
        invalidations[name] = [result["resources"]["reused"],result["audit"]["status"],result["status"]]
    return dict(status=[first["status"],changed["status"],changed["audit"]["status"]],
                choices=[v["cases"][0]["default"]["actions"] for v in (first,changed)],
                reuse=[a["receipt"]==b["receipt"],a["graph"]!=b["graph"],a["scores"]!=b["scores"],
                       b["scores"][0]["reused"],b["reused_from"]==first["program"]],
                hot=changed["resources"],cold=changed["audit"]["cold"]["resources"],invalid=invalidations)


def client(script,*options):
    p = subprocess.run([sys.executable,"-B","-X","utf8","examples/agent/"+script+".py",*options],
                       capture_output=True,timeout=480)
    if p.returncode or p.stderr:
        raise ValueError("agent client failed "+p.stderr.decode("utf8","replace")[-320:])
    return json.loads(p.stdout)


def repair():
    def run(option):
        return client("repair","--state","study.sqlite",option)
    first = run("--pause")
    before,paused = first["before"],first["paused"]
    issue = next(d for d in before["diagnostics"] if d["code"]=="E_DECREASE")
    final = run("--resume")
    after = final["after"]
    change, = final["comparison"]["checks"]["cases"]
    return dict(failed=[issue["code"],issue["status"],issue["editable"],issue["facts"]["choices"][-1]["action"],
                        "decreaseOK" in before["proof"]["failed"],first["replay"]["status"]],
                paused=[first["status"],first["restored"]==before["revision"],
                        paused["cases"][0]["frontier"],paused["proof"]["reason"]],
                resumed=[final["status"],after["revision"]==paused["revision"],
                         after["resumed_from"]==paused["index"],after["status"],after["audit"]["status"],
                         after["cases"][0]["paths"],after["ticket"],after["trust"]["implementation_refinement"]],
                regression=[change["before"],change["after"],after["regression"][0]["status"]])


def research():
    report = client("research")
    paused,upper,result = (report[k] for k in ("paused","upper","result"))
    return dict(counterexample=report["failure"]["replay"]["certificate"]["inputs"],
                threshold=report["proposal"]["parameter"],resumed=[bool(paused["pending"]),
                upper["resumed_from"]==paused["ref"],upper["proof"]["branches"]["small"]["weights"][-1]],
                bounds=[report["status"],upper["program_upper"],result["class_lower"],result["gap"],
                        result["attainment"]["status"],"tightRatio" in result["proof"]["combination"]["axioms"],
                        result["pending"],result["implementation_refinement"]])


if __name__=="__main__":
    sys.path.insert(0,str(Path.cwd()))
    print(json.dumps(dict(edit=edit(),incremental=incremental(),repair=repair(),research=research())))
