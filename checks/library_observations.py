"""Observe the frozen extension and lemma withdrawal through the candidate APIs."""
import json
from pathlib import Path
import sys


def observe():
    from checks.freeze import verify
    from core.knowledge import Catalog
    from core.math import Diagnostic, load
    from core.method_runs import Dependencies
    from core.program import run
    from formal import vector
    from frontends.knowledge import LIBRARY, capacity_query
    from library.allocation.data import snapshot
    from library.capacity import Capacity
    from tests.p7.unweighted import D, EXACT, LIB, MATCH, MODEL, PIN, SEARCH, TEXT, TWICE, compile_source

    def denied(fn, *args, **kwargs):
        try:
            fn(*args, **kwargs)
        except Diagnostic as exc:
            return exc.code
        raise ValueError("accepted invalid evidence")

    sample = load(D/"path.json")
    instance = MODEL.bind(sample)
    exact, approx = [run(p,task,instance) for p,task in ((SEARCH,EXACT),(MATCH,TWICE))]
    proof = vector.verify(MATCH,TWICE,LIB)
    broken = compile_source(TEXT.replace("selected[right[edge]] = 1","selected[right[edge]] = 0"))
    graph = proof["graph"]
    rejected = denied(vector.verify,broken,TWICE,LIB,graph)
    freeze = verify(expect=PIN)
    spec = load(LIBRARY)
    selection = Capacity.from_snapshot(snapshot(load("examples/production/task.json"),"repair2")).select(["H"])
    catalog = Catalog(spec)
    lemma = "reserve_floor@1"
    removed = Catalog(spec,withdrawn=[lemma])
    g = Dependencies(catalog)
    g.add("left","proof","a",[lemma])
    g.add("right","proof","b",[lemma])
    g.add("joined","instance","both",["left","right"])
    g.add("second","instance","one",["right"])
    g.add("independent","instance","other",["residual_flow@1"])
    before = g.snapshot()
    lost = g.impact(dict(withdrawn=[lemma],replace={}))
    forged = load(LIBRARY)
    forged["entries"][0]["proved"] = True
    return dict(sample=sample, model=[EXACT.contract.problem.id,TWICE.contract.problem.id,MODEL.id],
                executions=[[a["status"],a["exit"]["point"]["x"],a["exit"]["objective"]] for a in (exact,approx)],
                proof=[proof["program_theorem"],graph["scope"]["subject"]==MATCH.bind(TWICE).id,
                       proof["trust"]["implementation_refinement"],proof["axioms"]],
                refused=[rejected,vector.verify(broken,TWICE,LIB)["program_theorem"]],
                freeze=[freeze["baseline"],freeze["status"],freeze["changed"],freeze["prohibited"],freeze["deleted"]],
                forged=denied(Catalog,forged), denied=denied(capacity_query,removed,selection,replay=True),
                entries={m["entry"]:m["status"] for m in catalog.search(selection.facts(),selection.goal())},
                dependency=before, lost=lost, unchanged=before==g.snapshot())


if __name__ == "__main__":
    sys.path.insert(0,str(Path.cwd()))
    print(json.dumps(observe()))
