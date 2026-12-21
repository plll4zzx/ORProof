"""Collect B14 rule references and data diagnostics from the frozen public paths."""
from copy import deepcopy
import json
from pathlib import Path
import sys


def observe():
    from core.math import Diagnostic, identity
    from frontends.production import analyze
    from library.allocation.projection import project

    task = json.loads(Path("examples/production/task.json").read_bytes())
    binding, = json.loads(Path("examples/tasks/periods-ab.json").read_bytes())["transforms"]
    def reject(fn, *args):
        try:
            fn(*args)
        except Diagnostic as exc:
            return [exc.code,exc.path]
        raise ValueError("unexpected acceptance")

    report = analyze(task,"late",limit=1)
    ignored = deepcopy(task)
    del ignored["rules"]["BR03"]
    unconfirmed = deepcopy(task)
    rule = unconfirmed["rules"]["BR03"]
    rule["approval"] = "unconfirmed"
    rebound = deepcopy(binding)
    rebound["rules"]["deadline"]["digest"] = identity("rule",dict(rule,key="BR03"))
    trial = analyze(unconfirmed,"late",limit=1)
    rejected = {}
    for key,path,value in (("unit",("units","capacity"),"kg"),
                           ("missing",("scenarios","base","capacity",2),None),
                           ("shape",("scenarios","base","capacity"),[3,3,0]),
                           ("expired",("scenarios","base","as_of"),task["provenance"]["valid_until"]),
                           ("early",("scenarios","base","as_of"),"2026-12-20T05:59:59+08:00"),
                           ("kind",("provenance","kind"),"unspecified"),
                           ("version",("revision",),"")):
        altered = deepcopy(task)
        here = altered
        for k in path[:-1]:
            here = here[k]
        here[path[-1]] = value
        rejected[key] = reject(analyze,altered,"base")
    inputs = {}
    for kind in ("observed","forecast","synthetic"):
        changed = deepcopy(task)
        changed["provenance"]["kind"] = kind
        r = analyze(changed,"base",limit=1)
        inputs[kind] = [r["snapshot"],r["status"],r["provenance"],r["units"],r["release"]]
    return dict(task=task,binding=binding,forms=report["formulations"],recovery=report["no_deadline"]["recovery"],
                original=report["status"],claim=report["no_deadline"]["original_status"],
                omitted=reject(analyze,ignored,"late"),rebound=rebound,
                pending=[trial["unconfirmed"],trial["release"],reject(project,unconfirmed,rebound)],
                projected=project(task,binding)[3]["clauses"],rejected=rejected,inputs=inputs)


if __name__ == "__main__":
    sys.path.insert(0,str(Path.cwd()))
    print(json.dumps(observe()))
