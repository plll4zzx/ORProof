"""Single-thread proposal search under matched elapsed-time limits.

No proof jobs are counted as search or run under this timer. The recorded
ranks come from LP proposals; only a separate proof replay can certify them.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from time import perf_counter

from orproof import packing
from orproof.packing_search import encoded, write
from tests.p7 import pricing_search as search


class Deadline(Exception):
    pass


def run(raw,warm,options,out,hold,clock=perf_counter):
    out.mkdir()
    events = Counter()
    saved = []
    begin = clock()
    with (out/"history.jsonl").open("x",encoding="utf8") as log:
        def record(event):
            now = clock()-begin
            late = now>options["seconds"]
            print(json.dumps(dict(event,seconds=now,late=late)),file=log,flush=True)
            if late:
                raise Deadline
            events[event["event"]] += 1

        def checkpoint(epoch,rank,candidate):
            # Charge certificate construction, serialization, writing and hashing.
            path = out/f"epoch-{epoch}.json"
            write(path,(json.dumps(candidate,separators=(",",":"))+"\n").encode())
            row = dict(epoch=epoch,rank=rank,file=path.name,digest=packing.digest(path.read_bytes()))
            row["seconds"] = clock()-begin
            record(dict(row,event="checkpoint"))
            saved.append(row)

        state = "finished"
        try:
            search.propose(raw,warm,options["seed"],options["passes"],record,
                           local_rounds=options["local_rounds"],refinements=options["refinements"],
                           hold_prices=hold,checkpoint=checkpoint)
        except Deadline:
            state = "deadline"
    best = max(saved,key=lambda row:row["rank"],default=None)
    result = dict(state=state,hold_prices=hold,elapsed=clock()-begin,events=dict(events),
                  checkpoints=saved,best=best,scope="untrusted_search_only")
    write(out/"result.json",encoded(result))
    return result


def pair(model,warm_path,out,seconds,seed):
    import highspy
    if seconds<=0:
        raise ValueError("expected a positive search budget")
    raw,warm = packing.read(model),warm_path.read_bytes()
    options = dict(seed=seed,passes=3,refinements=64,local_rounds=12,threads=1,
                   seconds=seconds,model=packing.digest(raw),warm=packing.digest(warm),
                   solver=highspy.Highs().version(),order=["fixed","walk"],
                   sources={p.name:packing.digest(p.read_bytes().replace(b"\r\n",b"\n"))
                            for p in (Path(__file__),Path(search.__file__))})
    out.mkdir(parents=True,exist_ok=False)
    write(out/"registration.json",encoded(options))
    print("registration",packing.digest(encoded(options)),flush=True)
    for name in options["order"]:
        result = run(raw,warm,options,out/name,name=="fixed")
        print(name,result["state"],result["elapsed"],result["events"],result["best"],flush=True)


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("model","warm","out"):
        cli.add_argument(name,type=Path)
    cli.add_argument("--seconds",type=int,default=90)
    cli.add_argument("--seed",type=int,default=17)
    args = cli.parse_args()
    pair(args.model,args.warm,args.out,args.seconds,args.seed)
