"""A JSON Lines client for a budgeted ratio study. It reads no host internals."""
import argparse
from contextlib import contextmanager
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]


@contextmanager
def session(task, state, budget, checkpoint=None):
    cmd = [sys.executable,"-B","-m","frontends.agent","--gap",str(Path(task).resolve()),
           "--state",str(Path(state).resolve()),"--gap-budget",str(budget)]
    if checkpoint is not None:
        cmd.extend(["--expect-state",checkpoint])
    with subprocess.Popen(cmd,cwd=ROOT,stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                          text=True,encoding="utf8") as child:
        def request(op, **args):
            print(json.dumps(dict(schema="orproof.agent.v1",op=op,**args)),file=child.stdin,flush=True)
            line = child.stdout.readline()
            if not line:
                raise RuntimeError("no response from agent")
            reply = json.loads(line)
            if reply["status"]!="ok":
                raise RuntimeError(reply.get("result",reply)["diagnostic"]["code"])
            return reply

        try:
            yield request
        finally:
            child.stdin.close()


def begin(request):
    start = request("inspect")
    baseline = request("check",revision=start["head"],cursor=start["cursor"],limits=dict(rules=3))
    if baseline["result"]["report"]["status"]!="open" or not start["result"]["allowed"]:
        raise RuntimeError("expected an unresolved baseline with available edits")
    patch = dict(schema="orproof.gap-patch.v1",task=start["task"],base=start["head"],
                 edits=start["result"]["allowed"])
    plan = request("apply",cursor=baseline["cursor"],patch=patch)
    return request("check",revision=plan["head"],cursor=plan["cursor"],limits=dict(rules=1))


def finish(request):
    current = request("inspect")
    ticket = current["result"]["ticket"]
    if ticket is None:
        raise RuntimeError("no interrupted study")
    done = request("resume",cursor=current["cursor"],ticket=ticket)
    if done["result"]["ticket"] or done["result"]["report"]["graph"]["frontier"]:
        raise RuntimeError("more work remains")
    head = current["head"]
    comparison = request("compare",base=current["result"]["revision"]["parent"],revision=head)
    last = comparison["result"]["revision"]
    if last["digest"]!=done["result"]["report"]["id"]:
        raise RuntimeError("inconsistent report")
    return done


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task",type=Path)
    parser.add_argument("--state",type=Path,required=True)
    parser.add_argument("--budget",type=int,default=64)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--pause",action="store_true")
    group.add_argument("--resume",metavar="CHECKPOINT")
    args = parser.parse_args()
    with session(args.task,args.state,args.budget,args.resume) as request:
        reply = begin(request) if args.pause else finish(request)
        history = request("history")["result"]
        row = reply["result"]
        report = row["report"]
        print(json.dumps(dict(checkpoint=reply["checkpoint"],revision=reply["head"],digest=report["id"],
                              status=report["status"],frontier=report["graph"]["frontier"],
                              spent=history["spent"],remaining=reply["remaining"],recovery=history["recovery"],
                              baseline=report["baseline"],routes=report["routes"],reused=row["reused"])))
        return 0 if (row["ticket"] if args.pause else report["status"]=="proved") else 2


if __name__=="__main__":
    raise SystemExit(main())
