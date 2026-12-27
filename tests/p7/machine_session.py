"""Organizer-side sequential receipts for public machine studies.

Keep the latest receipt digest outside the session directory. Only the
projected feedback goes to the participant. Usage is supplied by the runner,
not a claim that this Python process has isolated or metered the participant.
"""
import argparse
import json
from math import isfinite
from pathlib import Path
from time import perf_counter

from orproof import packing
from orproof.packing_search import encoded, write
from tests.p7 import machine_study as study


def read(path):
    return json.loads(path.read_bytes(),object_pairs_hook=packing.unique)


def digest(path):
    return packing.digest(path.read_bytes())


def files(folder):
    index = {}
    for p in sorted(folder.rglob("*")):
        if p.is_symlink():
            raise ValueError("linked evidence")
        if p.is_file() and p!=folder/"receipt.json":
            index[p.relative_to(folder).as_posix()] = digest(p)
    return index


def account(previous, usage, seconds, doc):
    """Usage deltas exclude host checks. Peak resources are not additive."""
    study.trial.po.fields(usage,["seconds","tokens","peak_bytes","threads","tool_calls"])
    for k,n in usage.items():
        if k=="seconds":
            if type(n) not in (float,int) or not 0<=n or not isfinite(n):
                raise ValueError("invalid agent time")
        elif type(n) is not int or n<0 or (k in ("peak_bytes","threads","tokens") and n==0):
            raise ValueError("invalid resource counter")
    if type(seconds) not in (int,float) or not 0<=seconds or not isfinite(seconds):
        raise ValueError("invalid check duration")
    limits = doc["common"]["limits"]
    prev = previous or dict(tokens=0,tool_calls=0,peak_bytes=0,threads=0,
                            agent_seconds=0,check_seconds=0)
    totals = dict(tokens=prev["tokens"]+usage["tokens"],
                  tool_calls=prev["tool_calls"]+usage["tool_calls"],
                  peak_bytes=max(prev["peak_bytes"],usage["peak_bytes"]),
                  threads=max(prev["threads"],usage["threads"]),
                  agent_seconds=prev["agent_seconds"]+usage["seconds"],
                  check_seconds=prev["check_seconds"]+seconds)
    totals["initial_seconds"] = limits["seconds"]-doc["remaining_seconds"]
    totals["seconds"] = totals["initial_seconds"]+totals["agent_seconds"]+totals["check_seconds"]
    exceeded = [k for k in ("tokens","tool_calls","threads","seconds") if totals[k]>limits[k]]
    if totals["peak_bytes"]>limits["memory_bytes"]:
        exceeded.append("memory_bytes")
    return totals,exceeded


def restore(root, doc, packet, head):
    """A caller-pinned head prevents a deleted suffix being silently accepted."""
    history,totals,parent,closed = [],None,packet,False
    if root.is_symlink():
        raise ValueError("linked session")
    steps = list(root.iterdir()) if root.exists() else []
    if {p.name for p in steps}!={str(j) for j in range(len(steps))}:
        raise ValueError("non-contiguous history")
    for j in range(len(steps)):
        folder = root/str(j)
        file = folder/"receipt.json"
        if closed or folder.is_symlink() or not file.is_file() or file.is_symlink():
            raise ValueError("closed or incomplete history")
        receipt = read(file)
        if (receipt["parent"]!=parent or receipt["packet"]!=packet or receipt["index"]!=j
                or receipt["files"]!=files(folder)):
            raise ValueError("altered receipt history")
        entry = read(folder/"entry.json")
        totals,exceeded = account(totals,entry["usage"],receipt["check_seconds"],doc)
        if totals!=receipt["totals"] or exceeded!=receipt["exceeded"]:
            raise ValueError("accounting drift")
        history.append(entry["submission"])
        parent,closed = digest(file),receipt["closed"]
    if parent!=head:
        raise ValueError("different receipt head")
    return history,totals,closed


def advance(packet_path, pin, head, root, entry):
    start = perf_counter()
    doc = study.load_packet(packet_path,pin)
    history,previous,closed = restore(root,doc,pin,head)
    n = len(history)
    limit = doc.get("remaining_attempts",doc["common"]["limits"]["attempts"])
    if closed or n>=limit:
        raise ValueError("session closed")
    study.trial.po.fields(entry,["submission","usage"])
    seconds = perf_counter()-start
    totals,over = account(previous,entry["usage"],seconds,doc)
    folder = root/str(n)
    folder.mkdir(parents=True,exist_ok=False)
    write(folder/"entry.json",encoded(entry))
    feedback,state = None,"over_budget"
    if not over:
        try:
            # Include the actual cost of rechecking all earlier submissions.
            feedback = study.submit(packet_path,pin,history+[entry["submission"]],folder/"run")
            state = "passed" if feedback["passed"] else "unresolved"
        except Exception as exc:
            # A tool failure is never a successful rejection or a discarded try.
            write(folder/"failure.json",encoded(dict(error=type(exc).__name__,message=str(exc))))
            state = "execution_failed"
        seconds = perf_counter()-start
        totals,over = account(previous,entry["usage"],seconds,doc)
        if over:
            feedback,state = None,"over_budget"
    receipt = dict(packet=pin,parent=head,index=n,check_seconds=seconds,totals=totals,
                   exceeded=over,state=state,closed=(n+1>=limit or state!="unresolved"),
                   accounting="runner_reported",isolation="not_attested",files=files(folder))
    file = folder/"receipt.json"
    write(file,encoded(receipt))
    return dict(head=digest(file),state=state,closed=receipt["closed"],feedback=feedback)


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("packet","entry","directory"):
        cli.add_argument(name,type=Path)
    cli.add_argument("--expect",required=True)
    cli.add_argument("--head",required=True)
    args = cli.parse_args()
    print(json.dumps(advance(args.packet,args.expect,args.head,args.directory,read(args.entry))))
