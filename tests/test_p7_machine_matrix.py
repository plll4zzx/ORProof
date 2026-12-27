"""Separate expectations for the nine public program controls.

Only test the emitted obligations here. The actual claims require kernel runs.
"""
import json
from time import perf_counter
import unittest

from tests.p7 import machine_trial as trial
from tests.p7.machine_controls import study_cases

# Number of local premises, taken-or-not branch visits, complete loop ranks.
EXPECTED = {
    "assignment1": (2,1,[]), "assignment2": (0,1,[]), "assignment3": (0,1,[]),
    "choose2": (0,2,[2,1,0]), "choose3": (0,3,[3,2,1,0]), "choose4": (0,4,[4,3,2,1,0]),
    "cover1": (1,2,[2,1,0]), "cover2": (1,2,[2,1,0]), "cover3": (1,2,[2,1,0]),
}


def required(count,kind):
    graph = {"mapping":[]}
    root = ["mapping"]
    if kind!="lower":
        graph["candidate"] = ["mapping"]
        root.append("candidate")
    if kind!="upper":
        parts = [f"part{i}" for i in range(count)]
        for name in parts:
            graph[name] = ["mapping"]
        graph["globalBound"] = ["mapping",*parts]
        root.append("globalBound")
    graph["resultFromBytes"] = root
    return graph


def matrix():
    rows = []
    for label,raw,ref in study_cases():
        count,branches,ranks = EXPECTED[label]
        run = trial.execute(raw,ref["source"])
        ctl = trial.trace_goals.outline(run[2],run[-1])
        observed = [v["rank"] for v in ctl["visits"]]
        events = (observed.count(None)==branches and [r for r in observed if r is not None]==ranks
                  and [s["operation"] for s in ctl["sites"]]==(["while","if"] if ranks else ["if"]))
        for kind in ("upper","lower","optimal"):
            expected = required(count,kind)
            request = dict(kind=kind,model=trial.packing.digest(raw),
                           value=trial.po.number(run[-1]["exit"]["objective"]))
            proposal = dict(ref,witnesses={}) if kind=="upper" else ref
            actual,missing,code,names,_ = trial.linked_module(raw,request,proposal,run)
            graph = {g["name"]:g["depends"] for g in actual}
            cuts = []
            for name in expected:
                if name.startswith("part") or name=="globalBound":
                    w = {k:v for k,v in proposal["witnesses"].items() if k!=name}
                    _,need,source,claims,_ = trial.linked_module(raw,request,dict(proposal,witnesses=w),run)
                    cuts.append(dict(removed=name,missing=need,emitted=source is not None or bool(claims)))
            rows.append(dict(label=label,kind=kind,events=events,omitted=sorted(expected.keys()-graph.keys()),
                             extra=sorted(graph.keys()-expected.keys()),duplicates=len(actual)-len(graph),
                             wrong_edges=sorted(k for k in graph.keys()&expected.keys() if graph[k]!=expected[k]),
                             pending=missing,linked=bool(code) and {"controlCatalog","controlCovered",
                             "checkedVisits","inputLink","certifiedResult"}<=set(names),cuts=cuts))
    return rows


def lower_replays(out):
    """Pair each emitted lower-only module with a fresh run from saved inputs."""
    out.mkdir(parents=True,exist_ok=False)
    version = trial.build()
    for label,raw,ref in study_cases():
        folder = out/label
        folder.mkdir()
        value = trial.po.number(trial.execute(raw,ref["source"])[-1]["exit"]["objective"])
        goal = dict(model=trial.packing.digest(raw),kind="lower",value=value)
        request = dict(submission=ref,goal=goal,protocol=trial.protocol(),toolchain=version)
        pin = trial.digest(request)
        trial.write(folder/"input.mps",raw)
        trial.write(folder/"request.json",trial.encoded(request))
        reports = []
        for tag in ("initial","cold"):
            start = perf_counter()
            model = (folder/"input.mps").read_bytes()
            doc = json.loads((folder/"request.json").read_bytes(),object_pairs_hook=trial.packing.unique)
            if trial.digest(doc)!=pin or trial.packing.digest(model)!=goal["model"]:
                raise ValueError("different lower request")
            candidate = doc["submission"]
            run = trial.execute(model,candidate["source"])
            path = folder/tag
            result = trial.check(model,doc["goal"],candidate,run,path)
            report = dict(request=pin,result=result,trace=trial.digest(run[-1]))
            trial.write(path/"execution.json",trial.encoded(run[-1]))
            trial.write(path/"report.json",trial.encoded(dict(report,seconds=perf_counter()-start)))
            reports.append((report,trial.artifacts(path)))
        if reports[0]!=reports[1] or result["status"]!="accepted":
            raise ValueError("unverified lower: "+label)
        print(label,value,pin,flush=True)


class Matrix(unittest.TestCase):
    def test_goals_and_dependencies(self):
        rows = matrix()
        self.assertEqual(len(rows),27)
        self.assertEqual({(r["label"],r["kind"]) for r in rows},
                         {(k,g) for k in EXPECTED for g in ("upper","lower","optimal")})
        self.assertEqual(sum(len(r["cuts"]) for r in rows),28)
        for r in rows:
            with self.subTest(label=r["label"],kind=r["kind"]):
                self.assertTrue(r["events"] and r["linked"])
                for field in ("omitted","extra","duplicates","wrong_edges","pending"):
                    self.assertFalse(r[field],field)
                for cut in r["cuts"]:
                    self.assertEqual(cut["missing"],[cut["removed"]])
                    self.assertFalse(cut["emitted"])


if __name__=="__main__":
    print(json.dumps(matrix(),indent=2))
