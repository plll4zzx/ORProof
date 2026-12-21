"""Recheck decision recovery, wrong parameters, objective loss and expired inputs on B14."""
from copy import deepcopy
import json
from pathlib import Path
import sys


def observe():
    from core.decision import Replay
    from core.math import Diagnostic, load
    from frontends.task import execute
    from library.allocation.data import snapshot
    from library.allocation.dispatch import Dispatch
    from library.allocation.model import formulate

    def refused(fn,*args,**opts):
        try:
            fn(*args,**opts)
        except Diagnostic as e:
            return [e.code,e.path]
        raise ValueError("accepted mismatch")

    task = load("examples/production/task.json")
    manifest = load("examples/tasks/periods-bc.json")
    result = execute(Path.cwd(),manifest,[],prove=True,cold=True)
    index, execution, proof = (result[k] for k in ("compiled","execution","proof"))
    _,flow,_ = formulate(snapshot(task,"base"))
    altered = flow.candidate()
    altered["parameters"]["buckets"][-2:] = reversed(altered["parameters"]["buckets"][-2:])
    baseline = task["baseline"]
    points = [sum(baseline,[]),sum([baseline[0],baseline[2],baseline[1]],[])]
    decoded = [flow.decode(flow.encode(dict(x=p))) for p in points]
    swapped = deepcopy(result)
    swapped["execution"]["projection"]["decision"] = points[0]
    events = load("examples/production/events.json")["events"]
    log = Replay(Dispatch(task),events).run()
    return dict(projected=execution["projection"],point=execution["exit"]["point"],
                compiled=[index[k+"_ref"] for k in ("revision","task","program","subject")],
                executed=[execution[k] for k in ("task","program","subject")],
                checked=[proof[k] for k in ("revision","task","point","scope","status","business_optimality","publication")],
                original=proof["original"]["axioms"],
                decisions=[[d["point"]["x"],d["score"]] for d in decoded],
                mapping=refused(flow.replay,altered),
                swap=refused(execute,Path.cwd(),manifest,[],saved=swapped,prove=True),
                gates=[[row["id"],row["outcome"]["status"],row["outcome"]["reasons"]]
                       for row in log["results"] if row["id"] in ("weaker","old","expired")])


if __name__ == "__main__":
    sys.path.insert(0,str(Path.cwd()))
    print(json.dumps(observe()))
