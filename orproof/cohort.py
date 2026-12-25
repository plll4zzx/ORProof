"""Organizer records for preregistration, isolated packets and local cohort replay."""
import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import subprocess

from checks import freeze
from core.math import fields, identity, load
from core.wire import REPORT
from .driver import ROOT, check, save, study
from . import research


SCHEMA = "orproof.cohort.v1"
ARMS = "ABC"
REVIEW_ERRORS = (ValueError,OSError,RuntimeError,TypeError,KeyError,IndexError,OverflowError,
                 subprocess.SubprocessError)


def digest(record):
    return identity(SCHEMA,record)


def instant(text):
    check(type(text) is str,"timestamp required")
    stamp = datetime.fromisoformat(text)
    check(stamp.utcoffset() is not None,"timezone required")
    return stamp


def labels(items):
    return all(type(x) is str and x.strip() for x in items)


def policy(config):
    fields(config,"/policy",("slots","agent","operations","budget","resources","scoring","retry"))
    research.validate_budget(config["budget"])
    check(type(config["slots"]) is int and config["slots"]>0,"positive preregistered count required")
    ops = config["operations"]
    check(type(ops) is list and ops and labels(ops) and len(set(ops))==len(ops),"allowed operations required")
    check(labels(config[k] for k in ("agent","scoring","retry")),"agent, scoring and retry rules required")
    bounds = config["resources"]
    check(type(bounds) is dict and bounds and labels(bounds) and
          all(type(n) is int and n>0 for n in bounds.values()),"positive resource limits required")


def git(*args):
    return subprocess.check_output(["git",*args],cwd=ROOT,encoding="utf8").strip()


def snapshot(pin):
    check(pin and os.getenv("ORPROOF_BASELINE")==pin,"external baseline required")
    commit = git("rev-parse","HEAD")
    check(not git("status","--porcelain","--untracked-files=normal"),"unclean candidate")
    audit = freeze.verify(expect=pin)
    check(audit["status"]=="unchanged","candidate drift")
    tools = research.version()
    check(tools["inventory"]==audit["current"] and git("rev-parse","HEAD")==commit,
          "candidate changed during registration")
    return dict(commit=commit,baseline=pin,documentation=digest(audit["documentation"]),tools=tools)


def seal(config,pin):
    policy(config)
    version = snapshot(pin)
    return dict(schema=SCHEMA,policy=config,version=version,
                frozen_at=datetime.now(timezone.utc).isoformat(),independent="unverified")


def validate(sealed):
    check(sealed["schema"]==SCHEMA,"unsupported registration")
    policy(sealed["policy"])
    check(snapshot(sealed["version"]["baseline"])==sealed["version"],"candidate mismatch")


def public_problems():
    """Exact decoded problems only. A miss cannot establish novelty."""
    paths = {}
    for path in sorted((ROOT/"examples").rglob("*.json")):
        problem = load(path)
        if isinstance(problem,dict) and problem.get("schema")=="orproof.problem.v1":
            paths.setdefault(digest(problem),[]).append(path.relative_to(ROOT).as_posix())
    return paths


def select(sealed,expected,entries,out):
    check(digest(sealed)==expected,"freeze mismatch")
    validate(sealed)
    config = sealed["policy"]
    check(type(entries) is list and len(entries)==config["slots"],"wrong preregistered count")
    start = instant(sealed["frozen_at"])
    now = datetime.now(timezone.utc)
    seen = set()
    cases = []
    public = public_problems()
    for index,entry in enumerate(entries):
        fields(entry,"/selection",("source","reviewer","selected_at","overlap","reference"))
        check(labels([entry["source"],entry["reviewer"]]),"source and reviewer required")
        check(start<instant(entry["selected_at"])<=now,"selection outside registration interval")
        check(entry["overlap"] in ("public","screened","unknown"),"overlap review required")
        ref = entry["reference"]
        check(ref["budget"]==config["budget"],"budget changed")
        matches = public.get(digest(ref["problem"]),[])
        check(not matches or entry["overlap"]=="public","public example requires public label")
        task = digest({key:ref[key] for key in research.TASK})
        check(task not in seen,"duplicate task")
        seen.add(task)
        folder = out/str(index+1)
        folder.mkdir()
        packets = research.issue(ref,folder)["packets"]
        groups = {arm:load(folder/(arm+".json")) for arm in ARMS}
        check(all(p["common"]["version"]==sealed["version"]["tools"] for p in groups.values()),
              "packet version mismatch")
        cases.append(dict(slot=index+1,task=task,public_matches=matches,
                          metadata={k:v for k,v in entry.items() if k!="reference"},
                          packets=packets))
    validate(sealed)
    return dict(schema=SCHEMA,freeze=sealed,cases=cases,independent="unverified")


def execute_final(packet,out,attempts):
    """Measure a local execution separately from family proof and external verification."""
    if not attempts or packet["common"]["data"] is None:
        return dict(status="no_candidate" if not attempts else "no_instance")
    last = REPORT.load(out/"history.json","/history")[-1]
    entry = out/str(len(attempts)-1)/"sources"/last["entry"]
    paths = [out/(key+".json") for key in research.TASK]
    budget = packet["common"]["budget"]
    result = study(None,last["files"][entry.name],out/"execution",entry=entry,action="run",
                   standard=(*paths[:3],paths[3:]),fuel=budget["fuel"],limit=budget["limit"])
    return dict(status=result["status"],exit=result.get("exit_status"),issue=result.get("issue"),
                revision=result.get("revision"),report=digest(result))


def observe(folder,packet,expected,out):
    check(identity(research.SCHEMA,packet)==expected,"packet drift")
    if not folder.exists() and not folder.is_symlink():
        return dict(outcome="missing",attempted=False,proved=False)
    check(folder.is_dir() and not folder.is_symlink(),"invalid receipt directory")
    if not (folder/"history.json").exists() and (folder/"absence.json").exists():
        check({p.name for p in folder.iterdir()}=={"absence.json"},"conflicting absence record")
        note = load(folder/"absence.json")
        fields(note,"/absence",("status","reason","packet"))
        check(note["packet"]==expected and note["status"] in ("skipped","timeout","unknown")
              and labels([note["reason"]]),"invalid absence record")
        return dict(outcome=note["status"],reason=note["reason"],attempted=None,proved=False,
                    evidence="declared_only")
    check(not (folder/"absence.json").exists(),"conflicting absence record")
    out.mkdir()
    report = research.submit(packet,expected,out,replay=folder)
    attempts = report["attempts"]
    observations = []
    for i,row in enumerate(attempts):
        cost = load(out/str(i)/"proof"/"cost.json")
        observations.append(dict(revision=row["revision"],elapsed_ns=cost["elapsed_ns"],calls=cost["calls"],
                                 modules=cost["modules"]["count"]))
    try:
        execution = execute_final(packet,out,attempts)
    except REVIEW_ERRORS as exc:
        execution = dict(status="unverified",reason=str(exc))
    return dict(outcome=report["status"],attempted=bool(attempts),proved=report["status"]=="family_checked",
                first_failure=report["first_failure"],replay_cost=observations,
                execution=execution,
                first_checked=bool(attempts) and attempts[0]["status"]=="family_checked",
                algorithm_preserved=bool(attempts) and all(r.get("same_algorithm") is True for r in attempts)
                if packet["arm"]=="B" else None,local_receipt=digest(report))


def summarize(rows):
    result = {}
    for arm in ARMS:
        data = [r["groups"][arm] for r in rows]
        counts = {}
        for r in data:
            counts[r["outcome"]] = counts.get(r["outcome"],0)+1
        attempted = sum(r["attempted"] is True for r in data)
        proved = sum(r["proved"] for r in data)
        measured = [r["execution"] for r in data if r.get("execution",{}).get("status")
                    not in (None,"no_candidate","no_instance","unverified")]
        executed = sum(r["status"]=="executed" and r["exit"]=="execution_checked" for r in measured)
        result[arm] = dict(registered=len(rows),attempted=attempted,unconfirmed=sum(
            r["attempted"] is None for r in data),proved=proved,outcomes=counts,
            proved_per_registered=[proved,len(rows)],proved_per_attempted=[proved,attempted] if attempted else None,
            independent_replays=0,executed=executed,execution_attempts=len(measured),
            execution_unverified=sum(r.get("execution",{}).get("status")=="unverified" for r in data),
            executed_per_registered=[executed,len(rows)])
    return result


def assess(roster,expected,packets,receipts,out):
    check(roster["schema"]==SCHEMA and digest(roster)==expected,"roster mismatch")
    sealed = roster["freeze"]
    validate(sealed)
    check(len(roster["cases"])==sealed["policy"]["slots"],"missing registered slot")
    check(receipts.is_dir() and not receipts.is_symlink(),"invalid receipt directory")
    slots = {str(i+1) for i in range(len(roster["cases"]))}
    check(all(p.name in slots and p.is_dir() and not p.is_symlink() for p in receipts.iterdir()),
          "unexpected receipt slot")
    rows = []
    for i,case in enumerate(roster["cases"],1):
        check(case["slot"]==i,"slot changed")
        source = receipts/str(i)
        if source.exists():
            check(all(p.name in set(ARMS) for p in source.iterdir()),"unexpected arm")
        dest = out/str(i)
        dest.mkdir()
        groups = {}
        for arm in ARMS:
            packet = REPORT.load(packets/str(i)/(arm+".json"),"/packet")
            check(packet["arm"]==arm and packet["common"]["budget"]==sealed["policy"]["budget"]
                  and digest({k:packet["common"][k] for k in research.TASK})==case["task"],"wrong case")
            check(identity(research.SCHEMA,packet)==case["packets"][arm],"packet drift")
            try:
                groups[arm] = observe(receipts/str(i)/arm,packet,case["packets"][arm],dest/arm)
            except REVIEW_ERRORS as exc:
                groups[arm] = dict(outcome="unverified",reason=str(exc),attempted=None,proved=False)
        rows.append(dict(slot=i,task=case["task"],groups=groups,overlap=case["metadata"]["overlap"],
                         public_matches=case["public_matches"],
                         reference_checked=bool(groups["A"].get("first_checked")),
                         algorithm_controlled=bool(groups["B"].get("algorithm_preserved")),
                         attribution="undetermined",independent="unverified"))
    validate(sealed)
    return dict(schema=SCHEMA,roster=expected,results=rows,summary=summarize(rows),
                acceptance="open",isolation="unverified",resource_enforcement="unverified")


def main(argv):
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    for key in ("freeze","select","assess"):
        mode.add_argument("--"+key,type=Path)
    parser.add_argument("--parent",type=Path)
    parser.add_argument("--receipts",type=Path)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--expect",required=True)
    args = parser.parse_args(argv)
    out = args.output.resolve()
    try:
        check(bool(args.parent)==bool(args.select) and bool(args.receipts)==bool(args.assess),
              "invalid action arguments")
        check(ROOT not in out.parents or ROOT/".tools" in out.parents,"use .tools or an external directory")
        if args.receipts:
            check(args.receipts.is_dir() and args.receipts.resolve() not in out.parents,"invalid receipt path")
        out.mkdir(parents=True)
        if args.freeze:
            name = "freeze"
            result = seal(REPORT.load(args.freeze,"/policy"),args.expect)
        elif args.select:
            name = "roster"
            result = select(REPORT.load(args.parent,"/freeze"),args.expect,REPORT.load(args.select,"/selection"),out)
        else:
            name = "assessment"
            result = assess(REPORT.load(args.assess,"/roster"),args.expect,args.assess.parent,args.receipts,out)
        save(out/(name+".json"),result)
        print(json.dumps(dict(record=name,digest=digest(result),acceptance="open")))
        return 0
    except REVIEW_ERRORS as exc:
        print(json.dumps(dict(status="open",reason=str(exc))))
        return 2
