"""Exercise derivation, revision replay and a fresh once-only evaluation on the frozen tree."""
import json
from pathlib import Path
import sys
from unittest.mock import patch


def reject(fn,*args,**kwargs):
    from core.math import Diagnostic
    try:
        fn(*args,**kwargs)
    except Diagnostic as e:
        return e.code
    raise ValueError("negative case accepted")


def parameters(task):
    from core.analysis import declare_analysis
    from core.contracts import declare_contract
    from core.math import load
    from core.program import lower
    from frontends.derive import verify
    from frontends.program_text import parse
    from library.schedule_model import Model
    from library.threshold import derive
    problem = task.contract.problem
    text = Path("examples/program/move_first.orp").read_text(encoding="utf8")
    seed = lower(problem,parse(text.replace("2 * bound < 3","1 * bound < 1"))[0])
    goal = load("examples/analysis/b01.json")
    points = []
    with patch.object(Model,"propose",side_effect=AssertionError("scheduled weights")):
        for n,d in ((5,4),(4,3),(7,5)):
            g = dict(goal["guarantees"][0],amount={"rat":[n,d]})
            new = declare_contract(problem,dict(goal,guarantees=[g]))
            other = declare_analysis(new,load("examples/analysis/offline.json"))
            r = verify(seed,other,local_only=True)
            c = r["condition"]
            points.append([r["requested"],c["direction"],c["minimum"],c["sufficient"],
                           r["status"],r["candidate_rejected"],r["program_theorem"]])
        child,saved = derive(seed,task)
    sources = {}
    branches = saved["projection"]["input"]["branches"]
    for k in ("largeLeft","largeRight"):
        source = next(row["origin"] for row in branches[k] if row["name"]=="carried")
        sources[k] = [sorted(source["goals"]),len(source["obligations"])]
    return dict(points=points,sources=sources,target=child.id,
                withdrawn=[reject(derive,seed,task,saved,withdrawn=[k])
                           for k in ("permutationOK","monotoneOK","workOK","pathCoverage","ledgerOK")])


def queue_checks(task,training,seed,scan):
    from core.program import replay
    from library.schedule_search import schedule_queue,schedule_space
    space = schedule_space(task,seed)
    queue = schedule_queue(space,training,[scan])
    prefix,_ = queue.run(2)
    state,revs = queue.run(3,prefix)
    first,agent,child = state["records"]
    path = []
    for r in (first,agent,child):
        rev = r["revision"]
        program = revs[rev["id"]].program
        path.append([r["origin"],r["status"],rev["id"],rev["parent"],len(program.procedures[0].blocks),
                     [p["objective"] for p in r["training"][0]["paths"]]])
    repaired = revs[child["revision"]["id"]].program
    old = first["witness"]
    original = revs[first["revision"]["id"]].program
    point = dict(branch="small",base=8,a=4,b=4,q=8,z=11)
    abstract,_ = schedule_queue(space,training[1:2],[scan],points=[point]).run(3)
    hint = abstract["records"][1]
    helper = dict(name="PassIndex",params=[["k","Nat"]],result="Nat",requires=[],
                  ensures=[["==","result","k"]],decreases=None,body=[["return","k"]])
    proposal = dict(scan,edits=[dict(op="fill",node="helpers",body=[helper]),
                                dict(op="fill",node="position",body=[["call","j","PassIndex",["i"]]])])
    edited,_ = schedule_queue(space,training[1:2],[proposal]).run(2)
    extra = edited["records"][1]
    return dict(path=path,prefix=[prefix["status"],prefix["spent"],len(prefix["pending"]),
                                  state==queue.run(3)[0]],target=agent["expansion"]["target"],
                witness=[old["actions"],old["violation"],replay(original,task,training[0],old)==old,
                         reject(replay,repaired,task,training[0],old),child["family"]],
                abstract=[hint["hints"][0]["abstract_gap"],hint["hints"][0]["counterexample"],
                          hint["witness"],hint["status"],abstract["records"][2]["hints"][0]["status"]],
                helper=[extra["status"],extra["family"],extra["expansion"]["status"]])


def select(task,training,seed,scan):
    from core.math import load
    from core.synthesis.rounds import Round
    from frontends.select import experiment
    policy = load("examples/synthesis/evaluation.json")
    patches = [scan,load("examples/synthesis/constant.patch.json")]
    def session(plan):
        return Round(Path("probe.sqlite"),"p5",experiment(task,training,seed,patches,plan))
    opened = []
    def held_out():
        opened.append(True)
        return load("examples/synthesis/holdout.json")
    round_ = session(policy)
    result = round_.start(held_out)
    frozen,evaluation = result["freeze"],result["evaluation"]
    def paths(rows):
        return [[[p["objective"],p["counts"]["reads"]] for p in trial["paths"]] for trial in rows]
    records = {row["revision"]["id"]:row for row in frozen["checkpoint"]["records"]}
    proofs = {}
    for key,proof in frozen["proofs"].items():
        evidence = proof["evidence"]
        proofs[key] = dict(check=[proof["status"],proof["task"],proof["program"],
                                  evidence["status"],evidence["program_upper"]],
                           paths=paths(records[key]["training"]))
    trials = {k:dict(paths=paths(row["trials"]),metrics=row["metrics"]) for k,row in evaluation["results"].items()}
    retune = session(dict(policy,metrics=["reads","objective"]))
    return dict(policy=frozen["policy"],stop=[frozen["stop"],frozen["spent"],frozen["remaining"],
                                              frozen["class_infeasibility"]],
                excluded=frozen["excluded"],ranking=frozen["ranking"],selected=frozen["selected"],
                scores=frozen["scores"],proofs=proofs,inputs=evaluation["inputs"],trials=trials,
                status=[result["status"],evaluation["freeze"]==frozen["id"],evaluation["evaluation_only"],
                        evaluation["implementation_refinement"]],
                blocked=[reject(retune.start),reject(round_.evaluate,held_out),len(opened)])


def main():
    sys.path.insert(0,str(Path.cwd()))
    from core.math import load
    from frontends.analysis import inputs
    task,training = inputs("examples/two_machines.json","examples/analysis/b01.json",
                           "examples/analysis/offline.json",
                           ["examples/analysis/"+n+".json" for n in ("bad_order","three_equal","empty")])
    args = (task,training,load("examples/program/greedy.json"),load("examples/synthesis/scan.patch.json"))
    print(json.dumps(dict(parameters=parameters(task),queue=queue_checks(*args),selection=select(*args))))


if __name__=="__main__":
    main()
