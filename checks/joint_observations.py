"""Collect cross-route and cross-domain evidence without giving proposals proof authority."""
from copy import deepcopy
import json
from pathlib import Path
import sys


def reject(fn,*args,**kwargs):
    from core.math import Diagnostic
    try:
        fn(*args,**kwargs)
    except Diagnostic as e:
        return e.code
    raise ValueError("accepted unsupported transfer")


def cover():
    from core.math import load
    from core.synthesis.research import replay
    from library.cover_research import search
    data = load("examples/research/triangle.json")
    routes = load("examples/research/routes.json")
    def study(**options):
        return search(data,routes,origin="agent",**options)
    both = study()
    fallback = study(withdraw=["round.0.optimal"])
    def checked(r,name):
        node = r["nodes"]["apply/"+name]
        proof = node["evidence"]
        kernel = proof["kernel"]
        return [node["status"],proof["contract"]==both["task"]["contract"],proof["answer"]["x"],
                proof["cost"],kernel["status"],kernel["scope"],"checkedOriginal" in kernel["axioms"]]
    return dict(task=[both["task"]["origin"],both["task"]==fallback["task"],
                      both["task"]["specification"]["guarantees"]],
                origin=sorted({v["origin"] for v in both["proposals"].values()}),
                initial=[both["goals"]["original"]["selected"],both["attempts"].count("weights")],
                proofs=[checked(both,"round.0"),checked(both,"dual.1"),checked(fallback,"dual.1")],
                withdrawn=[fallback["goals"]["original"]["selected"],
                           fallback["nodes"]["apply/round.0"]["status"],
                           fallback["nodes"]["apply/round.0.bound"]["status"],reject(replay,both,fallback)])


def fee(s):
    from core.math import load
    from library.allocation.discovery import discover
    opening = load("examples/production/opening.json")
    plain = discover(s)
    new = discover(s,opening=opening)
    def checked(r):
        proof = r["search"]["result"]
        return [r["best"],proof["lower"],"originalOptimal" in proof["kernel"]["axioms"],r["release"]]
    return dict(before=checked(plain),after=checked(new),
                change=[plain["structure"]["matrix"]==new["structure"]["matrix"],plain["scope"]!=new["scope"],
                        reject(discover,s,opening=opening,saved=plain)])


def knowledge(s):
    from core.knowledge import Catalog
    from core.math import load
    from frontends.knowledge import LIBRARY,capacity_query
    from library.capacity import Capacity
    spec = load(LIBRARY)
    catalog = Catalog(spec)
    order = Capacity.from_snapshot(s).select(["H"])
    warehouse = Capacity.read(load("examples/warehouse.json")).select(["West"])
    queries = [capacity_query(catalog,case,replay=True) for case in (order,warehouse)]
    first,second = [r["method"] for r in queries]
    results = [[r["method"]["status"],r["replay"]["entry"],r["replay"]["status"],
                r["replay"]["reserve_lower"]] for r in queries]
    spec["entries"][2]["theorem_ref"] = "self_certified"
    return dict(results=results,shared=[first["method"]==second["method"],first["pending"]!=second["pending"]],
                forged=reject(Catalog,spec))


def investigate_schedule(s):
    from core.knowledge import Catalog
    from core.math import load
    from core.synthesis.methods import combine
    from library.allocation.prefix import prefix_bound,prefix_problem
    from library.investigation import host,investigate,METHODS
    task = host()
    scan = load("examples/synthesis/scan.patch.json")
    study = investigate(task,scan)
    coarse = investigate(task,scan,refine=False)
    events = study["events"]
    before,child,methods,kernel = events[1],events[5],events[6],events[7]
    proof = kernel["proof"]
    given = deepcopy(scan)
    guard = given["edits"][0]["body"][-1][-1][0][1]
    guard[1][1],guard[2][1] = 2,3
    control = investigate(task,given,budget=6)["events"]
    catalog = Catalog(load(METHODS))
    branch,scope = prefix_problem(s)
    def run(**options):
        return combine(catalog,s.id,scope,scope,branch,["due","total"],**options)
    matched = run()
    blocked = run(unavailable=["due"])
    small = methods["runs"]["small"]
    lower = prefix_bound(s,matched["proposal"])
    return dict(tight=[study["status"],kernel["envelope"]["status"],proof["program_upper"],proof["class_lower"],
                       proof["lower_proof"]["comparison"]["checked"],"tightRatio" in proof["combination"]["axioms"],
                       study["selected"]==kernel["revision"]],
                attempts=[a["status"] for a in before["attempts"]],
                coarse=[coarse["pending"],coarse["selected"],coarse["spent"]],
                improvement=[child["change"],child["revision"]["program"]!=before["revision"]["program"],
                             control[-1]["change"],control[-1]["revision"]==control[1]["revision"]],
                controls=[[r["origin"],r["program"]==child["revision"]["program"]] for r in child["controls"]],
                transfer=[small["binding"]["revision"]==matched["binding"]["revision"],
                          small["equations"]!=matched["equations"],matched["outcome"],
                          lower["combination"]["weights"],lower["fixed"],lower["lower"],
                          reject(prefix_bound,s,small["proposal"])],
                missing=[blocked["missing"],blocked["proposal"],blocked["binding"]["status"]])


def main():
    sys.path.insert(0,str(Path.cwd()))
    from core.math import load
    from library.allocation.data import snapshot
    s = snapshot(load("examples/production/task.json"),"repair2")
    print(json.dumps(dict(cover=cover(),fee=fee(s),knowledge=knowledge(s),study=investigate_schedule(s))))


if __name__=="__main__":
    main()
