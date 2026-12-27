"""Profile byte decoding, checkpoint updates and boundary observations separately."""
import argparse
import json
from pathlib import Path

from orproof import packing
from tests.p7 import frame_profile, span_prefix


INDEX = """
namespace ORProof.RawMps
def indexTrial (q : Rules) (tokens : List Tokens) (lookup : Bool) :=
  tokens.foldl (fun t row =>
    let name := row[1]?.getD ""
    if lookup && t.has name then t else t.add name true) q.names
end ORProof.RawMps
"""


def probes(raw,columns,selected,*,row_index=False):
    prefix,waves,index = span_prefix.window_probe(raw,columns,selected)
    result = waves[:2]
    if row_index:
        stage,names,body,deps = result[0][0]
        result[0] = [(stage,names,body+INDEX,deps)]
    for w,entry in zip(waves[2:],index,strict=True):
        (_,names,code,deps), = w
        if not names[-1].startswith("boundary"):
            raise ValueError("expected a boundary observation")
        label = names[-2]
        before,after = code.rsplit("\ntheorem "+label+" :",1)
        end = "theorem "+names[-1]+" :"
        transition,boundary = after.split(end)
        result.append([("bytes",names[:-2],before,deps)])
        if row_index:
            rows = prefix[entry["start"]:entry["stop"]].split(b"\n")
            if entry["previous"]<0 or not all(len(r.split())==2 and r.split()[0] in
                    (b"N",b"E",b"L",b"G") for r in rows):
                raise ValueError("index profiling requires pure row declaration windows")
            first = entry["first_chunk"]
            tokens = span_prefix.tree(range(first,first+entry["chunks"]),"token","List.append")
            for stage,lookup in (("insert","false"),("lookupInsert","true")):
                n = stage+str(entry["state"])
                src = span_prefix.OPTIONS+f"""theorem {n} :
  ORProof.RawMps.indexTrial (stateAt states {entry["previous"]}).rules {tokens} {lookup} =
    (stateAt states {entry["state"]}).rules.names := by spanRefl"""
                result.append([(stage,[n],src,[names[-3]])])
        result.append([("transition",[label],span_prefix.OPTIONS+"theorem "+label+" :"+transition,
                        [names[-3]])])
        result.append([("boundary",[names[-1]],span_prefix.OPTIONS+end+boundary,deps)])
    return prefix,result,index


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("model",type=Path)
    p.add_argument("out",type=Path)
    p.add_argument("--columns",required=True,type=int)
    p.add_argument("--windows",required=True,type=int,nargs="+")
    p.add_argument("--row-index",action="store_true")
    a = p.parse_args()
    raw = packing.read(a.model)
    prefix,waves,index = probes(raw,a.columns,a.windows,row_index=a.row_index)
    metrics = frame_profile.profile(raw,waves,a.out)
    report = dict(scope="profile_only",source=metrics["model"],prefix=packing.digest(prefix),
                  columns=a.columns,ranges=index,seconds=metrics["seconds"],
                  timings=[[m["stage"],m["seconds"]] for m in metrics["modules"]])
    (a.out/"phases.json").write_bytes((json.dumps(report,indent=2)+"\n").encode())
    print(report["timings"])
