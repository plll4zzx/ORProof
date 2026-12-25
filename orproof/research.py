"""Issue separate research inputs, rebuild revision histories and compare first failures."""
import argparse
from hashlib import file_digest
import json
from pathlib import Path
import platform
import re
import subprocess

from core.math import fields, identity, load
from core.wire import MODULE, REPORT
from formal import kernel
from frontends.analysis import inputs
from .driver import ROOT, check, inventory, save
from .revisions import History
from .language import Profile

SCHEMA = "orproof.research.v1"
TASK = ("problem","contract","analysis","data")


def bundle(candidate):
    fields(candidate,"/candidate",("entry","files"))
    files = candidate["files"]
    check(type(files) is dict and type(candidate["entry"]) is str and
          candidate["entry"] in files and len(files)<=128,"expected entry and sibling sources")
    check(len({k.casefold() for k in files})==len(files),"ambiguous filenames")
    for name,text in files.items():
        check(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*\.orp",name) and type(text) is str,
              "expected sibling .orp files")
    check(sum(len(s.encode()) for s in files.values())<=MODULE.size,"source budget")
    return candidate


def algorithm(candidate):
    """A skeleton, not runnable until the caller supplies mandatory ranking terms."""
    files = {}
    for name,text in bundle(candidate)["files"].items():
        lines = []
        proof = False
        for line in Profile(text).lines:
            if line.indent==0:
                proof = line.token in ("theorem","prove")
            if proof or line.token in ("lemma","requires","ensures","decreases"):
                continue
            tokens = line.tokens
            if line.token=="while":
                tokens = tokens[:next((i for i,t in enumerate(tokens)
                                       if t in ("invariant","decreases")),len(tokens))]
            lines.append(" "*line.indent+" ".join(tokens))
        files[name] = "\n".join(lines)+"\n"
    return dict(entry=candidate["entry"],files=files)


def version():
    import z3
    return dict(inventory=inventory(),python=platform.python_version(),lean=kernel.build(kernel.ROOT),
                z3=z3.get_version_string())


def validate_budget(budget):
    fields(budget,"/budget",("attempts","fuel","limit"))
    check(all(type(v) is int and 0<v<=10000000 for v in budget.values())
          and budget["attempts"]<=32,"invalid research budget")


def packets(reference):
    fields(reference,"",(*TASK,"budget","candidate"))
    validate_budget(reference["budget"])
    common = {k:reference[k] for k in (*TASK,"budget")}
    common.update(version=version())
    full = bundle(reference["candidate"])
    return {arm:dict(schema=SCHEMA,common=common,arm=arm,given=given)
            for arm,given in zip("ABC",(full,algorithm(full),None))}


def materialize(common,out):
    paths = []
    for key in TASK:
        if key=="data" and common[key] is None:
            continue
        path = out/(key+".json")
        save(path,common[key])
        paths.append(path)
    standard = (*paths[:3],paths[3:])
    inputs(*standard)
    return standard


def issue(reference,out):
    groups = packets(reference)
    materialize(groups["A"]["common"],out)
    plan = {arm:identity(SCHEMA,p) for arm,p in groups.items()}
    for arm,p in groups.items():
        save(out/(arm+".json"),p)
    save(out/"plan.json",plan)
    return dict(status="issued",plan=identity(SCHEMA,plan),packets=plan)


def files(root):
    # Exclude timing observations and compiler logs. Feedback and generated code are bound.
    result = {}
    for p in root.rglob("*"):
        check(not p.is_symlink(),"linked artifact")
        if p.is_file() and p.name!="cost.json" and p.suffix in (".json",".lean",".orp"):
            with p.open("rb") as stream:
                result[p.relative_to(root).as_posix()] = file_digest(stream,"sha256").hexdigest()
    return result


def attempt(candidate,standard,folder,previous,budget,session):
    sources = folder/"sources"
    sources.mkdir(parents=True)
    for name,text in bundle(candidate)["files"].items():
        (sources/name).write_bytes(text.encode())
    entry = sources/candidate["entry"]
    evidence = folder/"proof"
    r = session.study(None,candidate["files"][entry.name],evidence,standard=standard,entry=entry,
              previous=previous,fuel=budget["fuel"],limit=budget["limit"])
    feedback = load(evidence/"feedback.json")
    return dict(candidate=identity(SCHEMA,candidate),status=r["status"],revision=r.get("revision"),
                issue=r.get("issue"),pending=feedback["pending"],changed=r.get("changed",[]),
                artifacts=files(folder))


def rebuild(packet,history,out,prior=None):
    common,arm = packet["common"],packet["arm"]
    budget = common["budget"]
    check(type(history) is list and len(history)<=budget["attempts"],"attempt budget exhausted")
    REPORT.encode(history,"/history")
    standard = materialize(common,out)
    save(out/"packet.json",packet)
    save(out/"history.json",history)
    previous = None
    rows = []
    with History() as session:
        for i,candidate in enumerate(history):
            if arm=="A" and i==0:
                check(candidate==packet["given"],"reference changed")
            folder = out/str(i)
            row = attempt(candidate,standard,folder,previous,budget,session)
            if arm=="B":
                try:
                    row["same_algorithm"] = algorithm(candidate)==packet["given"]
                except ValueError:
                    row["same_algorithm"] = None
            row["parent"] = rows[-1]["id"] if rows else None
            row["id"] = identity(SCHEMA,[identity(SCHEMA,packet),row])
            rows.append(row)
            previous = folder/"proof" if row["revision"] else None
    first = next((dict(index=i,issue=r["issue"]) for i,r in enumerate(rows)
                  if r["status"]!="family_checked"),None)
    report = dict(schema=SCHEMA,packet=identity(SCHEMA,packet),arm=arm,attempts=rows,
                  first_failure=first,status=rows[-1]["status"] if rows else "not_submitted",
                  remaining=budget["attempts"]-len(rows),attribution="undetermined")
    check(inventory()==common["version"]["inventory"],"source drift")
    if prior:
        recorded = files(prior)
        recorded.pop("report.json",None)
        check(recorded==files(out) and identity(SCHEMA,load(prior/"report.json"))==identity(SCHEMA,report),
              "receipt mismatch")
    save(out/"report.json",report)
    return report


def submit(packet,expected,out,candidate=None,previous=None,replay=None):
    check(identity(SCHEMA,packet)==expected,"packet mismatch")
    fields(packet,"",("schema","common","arm","given"))
    check(packet["schema"]==SCHEMA and packet["arm"] in ("A","B","C"),"unknown packet")
    common = packet["common"]
    fields(common,"/common",(*TASK,"budget","version"))
    validate_budget(common["budget"])
    check(common["version"]==version(),"version mismatch")
    if replay:
        return rebuild(packet,REPORT.load(replay/"history.json","/history"),out,replay)
    history = []
    if previous:
        from tempfile import TemporaryDirectory
        history = REPORT.load(previous/"history.json","/history")
        check(len(history)<common["budget"]["attempts"],"attempt budget exhausted")
        with TemporaryDirectory() as work:
            rebuild(packet,history,Path(work),previous)
    if candidate is not None:
        history.append(candidate)
    elif not previous and packet["arm"]=="A":
        history.append(packet["given"])
    else:
        check(not previous,"expected a new revision")
    return rebuild(packet,history,out)


def compare(reference,expected,receipts,out):
    groups = packets(reference)
    plan = {a:identity(SCHEMA,p) for a,p in groups.items()}
    check(identity(SCHEMA,plan)==expected,"plan mismatch")
    rows = {}
    for arm,path in zip("ABC",receipts,strict=True):
        folder = out/arm
        folder.mkdir()
        history = REPORT.load(path/"history.json","/history")
        rows[arm] = rebuild(groups[arm],history,folder,path)
    check(rows["A"]["attempts"],"missing reference")
    control = rows["A"]["attempts"][0]["status"]=="family_checked"
    comparable = control and all(r.get("same_algorithm") is True for r in rows["B"]["attempts"])
    observations = {}
    for arm,run in rows.items():
        failure = run["first_failure"]
        stage = failure["issue"]["stage"] if failure else None
        observations[arm] = dict(first_failed_stage=stage,submitted=len(run["attempts"]),
                                 final=run["status"],expected="family_checked",
                                 outcome="missing_input" if not run["attempts"] else
                                 "reference_open" if not control else
                                 "algorithm_uncontrolled" if arm=="B" and not comparable else
                                 "repaired" if failure and run["status"]=="family_checked" else
                                 "unresolved" if failure else "checked")
    result = dict(schema=SCHEMA,plan=expected,groups=rows,reference_checked=control,
                  observations=observations,
                  algorithm_controlled=comparable and bool(rows["B"]["attempts"]),
                  attribution="undetermined",independent="unverified",status="replayed")
    save(out/"report.json",result)
    return result


def main(argv):
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    for key in ("prepare","packet","compare"):
        mode.add_argument("--"+key,type=Path)
    parser.add_argument("--receipts",nargs=3,type=Path,metavar=("A","B","C"))
    parser.add_argument("--expect")
    parser.add_argument("--candidate",type=Path)
    parent = parser.add_mutually_exclusive_group()
    parent.add_argument("--previous",type=Path)
    parent.add_argument("--replay",type=Path)
    parser.add_argument("--output",type=Path,required=True)
    a = parser.parse_args(argv)
    out = a.output
    try:
        check(ROOT not in out.resolve().parents or ROOT/".tools" in out.resolve().parents,
              "use a fresh directory outside the checkout or under .tools")
        check(bool(a.compare)==bool(a.receipts) and bool(a.expect)==(not a.prepare)
              and not (a.candidate and a.replay)
              and (a.packet or not (a.candidate or a.previous or a.replay)),"invalid action arguments")
        out.mkdir(parents=True)
        if a.prepare:
            result = issue(REPORT.load(a.prepare,"/prepare"),out)
        elif a.compare:
            result = compare(REPORT.load(a.compare,"/compare"),a.expect,a.receipts,out)
        else:
            result = submit(REPORT.load(a.packet,"/packet"),a.expect,out,REPORT.load(a.candidate,"/candidate") if a.candidate else None,
                            a.previous,a.replay)
        print(json.dumps({k:v for k,v in result.items() if k not in ("groups","attempts")},ensure_ascii=False))
        return 0 if result["status"]!="open" else 2
    except (OSError,ValueError,RuntimeError,TypeError,KeyError,RecursionError,subprocess.SubprocessError) as exc:
        print(json.dumps(dict(status="open",reason=str(exc))))
        return 2
