"""Review a pinned, unmetered public snapshot. No participant scores enter the formal ledger."""
import argparse
from collections import Counter
from itertools import combinations
import math
from pathlib import Path

from tests.p7 import machine_public as bridge, machine_study as study, machine_trial as trial
from tests.p7.machine_outcomes import contrast, metrics, replay_round
from tests.p7.machine_review import read, require, review


def inventory(root,delivery):
    read(root/"delivery.json",delivery)
    files = {}
    for path in sorted(root.rglob("*")):
        require(not path.is_symlink(),"linked public evidence")
        if path.is_file():
            files[path.relative_to(root).as_posix()] = trial.packing.digest(path.read_bytes())
    return dict(delivery=delivery,files=files)


def valid_time(x):
    return type(x) in (float,int) and math.isfinite(x) and x>=0


def receipt(step,meta,parent,agent,spent):
    start = read(step/"start.json")
    who = start["agent"]
    require(type(who) is str and who.strip() and agent in (None,who)
            and valid_time(start["start"]) and start==dict(agent=who,start=start["start"],
            prompt=meta["prompt"],parent=parent),"different agent, prompt or parent")
    payload = (step/"response.json").read_bytes()
    info = read(step/"delivery.json")
    require(valid_time(info["seconds"]) and info==dict(start,seconds=info["seconds"],
            response=trial.packing.digest(payload),transport="organizer_transcription",
            timing="includes_dispatch_and_collection",usage="unmetered"),"different delivery")
    result = read(step/"outcome.json")
    check = result["check_seconds"]
    require(valid_time(check) and valid_time(result["elapsed"])
            and spent+info["seconds"]+check==result["elapsed"]
            and result["external_usage"]=="not_attested" and result["isolation"]=="context_only"
            and result["delivery"]==trial.digest(info) and result["packet"]==meta["packet"]
            and result["parent"]==parent,"invalid outcome")
    return who,bridge.parse(payload),result


def inspect(folder,doc,meta,baseline,reference,out):
    limit = doc.get("remaining_attempts",doc["common"]["limits"]["attempts"])
    steps = {p.name for p in folder.iterdir() if p.name!="prompt.txt"}
    require(len(steps)<=limit and steps==set(map(str,range(len(steps)))),"non-contiguous rounds")
    if not steps:
        return dict(state="not_submitted",final=None)
    agent,spent,head = None,0,meta["prompt"]
    entries,rows = [],[]
    for i in range(len(steps)):
        step = folder/str(i)
        agent,entry,outcome = receipt(step,meta,head,agent,spent)
        entries.append(entry)
        spent = outcome["elapsed"]
        head = trial.digest(outcome)
        state = outcome["state"]
        require((state=="over_budget")==(spent>doc["remaining_seconds"]),"wrong time limit")
        require(state=="unresolved" or i+1==len(steps),"attempt after closure")
        if state in ("execution_failed","over_budget"):
            require("feedback" not in outcome and (state=="over_budget" or "failure" in outcome),
                    "failed run cannot issue feedback")
            break
        run = step/"run"
        report = read(run/"result.json")
        # The bridge resubmits the whole prefix. Verify even repeated attempts.
        parent = trial.digest(doc.get("initial",{}))
        prefix = []
        for j,old in enumerate(entries):
            r,row = replay_round(run/str(j),doc,old,parent,out/str(i)/str(j))
            prefix.append(row)
            parent = row["request"]
        require(prefix[:-1]==rows and report["rows"]==prefix and report["packet"]==meta["packet"]
                and valid_time(report["seconds"]) and report["seconds"]<=outcome["check_seconds"]
                and report["resources"]=="external_accounting_pending"
                and report["attribution"]=="undetermined" and report["isolation"]=="not_attested",
                "different history")
        feedback = read(run/str(i)/"feedback.json")
        require(outcome["feedback"]==feedback and state==("passed" if feedback["passed"] else "unresolved"),
                "different outcome")
        rows = prefix
    if state=="unresolved" and len(steps)<limit:
        state = "in_progress"
    final = None
    if state in ("passed","unresolved"):
        final = dict(request=r["request"],upper=r["upper"],lower=r["lower"],status=r["status"],
                     shape_matches_reference=(r["shape"]==reference["shape"] if r.get("shape") else None),
                     **metrics(r,baseline))
    return dict(agent=agent,head=head,elapsed=spent,attempts=len(steps),state=state,rounds=rows,final=final,
                initial_seconds=doc["common"]["limits"]["seconds"]-doc["remaining_seconds"])


def cohort(study_root,root,snapshot,out):
    pin = snapshot["delivery"]
    require(inventory(root,pin)==snapshot,"changed snapshot")
    manifest = read(root/"delivery.json",pin)
    require(manifest["bridge"]==trial.packing.digest(Path(bridge.__file__).read_bytes().replace(b"\r\n",b"\n"))
            and manifest["resources"]=="not_attested" and manifest["isolation"]=="context_only"
            and manifest["scope"]=="public_exploratory","different bridge or scope")
    review(study_root,manifest["plan"])
    plan = read(study_root/"plan.json",manifest["plan"])
    require(set(plan["packets"])==set(manifest["index"]),"different cohorts")
    allowed = set(plan["packets"])
    for path in snapshot["files"]:
        require(path=="delivery.json" or any(path.startswith(key+"/") for key in allowed),
                "unregistered evidence")
    out.mkdir(parents=True,exist_ok=False)
    results,agents,groups = {},set(),{}
    for key,packet in plan["packets"].items():
        doc = read(study_root/"packets"/key/"packet.json",packet)
        prompt = bridge.prompt(doc).encode()
        meta = manifest["index"][key]
        folder = root/key
        require((folder/"prompt.txt").read_bytes()==prompt and
                meta==dict(packet=packet,prompt=trial.packing.digest(prompt)),"different prompt")
        label,_,mode,*arms = key.split("/")
        controls = study_root/"organizer"/label
        ref = read(controls/"A"/"initial"/"report.json")
        baseline = read(controls/mode/"initial"/"report.json") if arms else None
        result = inspect(folder,doc,meta,baseline,ref,out/key)
        if "agent" in result:
            require(result["agent"] not in agents,"participant reused")
            agents.add(result["agent"])
            print(key,result["state"],flush=True)
        results[key] = result
    for key in results:
        if key.endswith("/fixed"):
            pair = key.rsplit("/",1)[0]
            groups[pair] = {a+"-vs-"+b:contrast(results[pair+"/"+a],results[pair+"/"+b])
                            for a,b in combinations(("detailed","minimal","fixed"),2)}
    return dict(snapshot=trial.digest(snapshot),plan=manifest["plan"],scope="public_exploratory",
                resources="not_attested",isolation="context_only",feedback_advantage="undetermined",
                states=dict(Counter(row["state"] for row in results.values())),results=results,groups=groups)


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("root",type=Path)
    cli.add_argument("snapshot",type=Path)
    cli.add_argument("--expect",required=True)
    cli.add_argument("--study",type=Path)
    cli.add_argument("--out",type=Path)
    args = cli.parse_args()
    if args.study is None and args.out is None:
        snap = inventory(args.root,args.expect)
        with args.snapshot.open("xb") as f:
            f.write(trial.encoded(snap))
        print(trial.digest(snap))
    elif args.study is not None and args.out is not None:
        result = cohort(args.study,args.root,read(args.snapshot,args.expect),args.out)
        trial.write(args.out/"outcomes.json",trial.encoded(result))
        print(result["states"])
    else:
        cli.error("review requires both --study and --out")
