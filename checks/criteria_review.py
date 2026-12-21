"""Bind scenario-specific observations to registered tests without changing frozen code."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys

from . import criteria_tests
from .acceptance import candidate, decision, migration
from .acceptance.__main__ import evaluate
from .acceptance.oracle import require
from .input_review import encode
from .layer_review import same, write


def sources(spec):
    files = (Path(__file__),Path(spec.__file__),spec.PROBE)
    return {p.name:decision.digest(p.read_bytes().replace(b"\r\n",b"\n")) for p in files}


def check_tests(spec, report, registered, digest):
    registry = {**report["criteria"]["packages"],**report["criteria"]["requirements"]}
    raw = (json.dumps(registered,sort_keys=True,indent=2)+"\n").encode()
    same(decision.digest(raw),digest,"registered tests digest")
    criteria_tests.verify(registered,report["binding"],registry,spec.ITEMS)


def build_record(spec, report, tests):
    path,pin = tests
    registered = decision._read(Path(path),pin)
    check_tests(spec,report,registered,pin)
    with candidate.checkout(migration.CLIENT_FIX) as root:
        proc = subprocess.run([sys.executable,"-I","-B","-X","utf8",str(spec.PROBE)],
                              cwd=root,capture_output=True,timeout=1800)
        if proc.returncode or proc.stderr:
            raise ValueError("observation failed "+proc.stderr.decode("utf8","replace")[-500:])
    facts = json.loads(proc.stdout,object_pairs_hook=decision._unique)
    return dict(schema="orproof.criteria-review.v1",reviewer=spec.REVIEWER,source=sources(spec),
                binding=report["binding"],prior=report["review_sha256"],acceptance="open",
                tests_sha256=pin,registered=registered,facts=facts,results=spec.assess(facts))


def verify(spec, record, report):
    require(record["schema"]=="orproof.criteria-review.v1" and record["acceptance"]=="open" and
            record["reviewer"]==spec.REVIEWER,"scope")
    same(record["binding"],report["binding"],"candidate binding")
    same(record["prior"],report["review_sha256"],"ledger binding")
    same(record["source"],sources(spec),"reviewer changes")
    check_tests(spec,report,record["registered"],record["tests_sha256"])
    rows = spec.assess(record["facts"])
    require(set(rows)==set(spec.ITEMS),"incomplete criteria")
    same(record["results"],rows,"different conclusions")
    for key,row in rows.items():
        require(set(row["checks"])=={"positive","negative","independent"},key+"/coverage")
        for label,(expected,actual) in row["checks"].items():
            same(actual,expected,key+"/"+label)
    return rows


def populate(spec, sheet, report, path, pin):
    record = decision._read(path,pin)
    rows = verify(spec,record,report)
    same(sheet["binding"],report["binding"],"template binding")
    updated = deepcopy(sheet)
    for key,row in rows.items():
        same(sheet["items"][key],dict(status="PENDING",reason=""),key+"/already reviewed")
        rule = report["items"][key]
        require(rule["status"]=="PENDING",key+"/existing result")
        if "gap" in row:
            require(isinstance(row["gap"],str) and row["gap"].strip(),key+"/empty evidence gap")
            updated["items"][key]["reason"] = row["gap"]
            continue
        is_package = rule["kind"]=="package"
        criterion = report["criteria"]["packages" if is_package else "requirements"][key]
        scope = criterion["criterion"].split("|")[-2].strip() if is_package else criterion["source"]["requirement"][1]
        group = record["registered"]["groups"][key]
        registered = {name:record["registered"]["result"]["tests"][name] for name in group}
        checks = dict(row["checks"],registered=[dict.fromkeys(group,"passed"),registered])
        item = dict(status="PASSED",reviewer=spec.REVIEWER,reason=row["reason"],scope=scope,
                    trust=spec.TRUST+criterion.get("limit",""),artifacts=[dict(file=path.name,sha256=pin)],
                    observations={k:dict(command="python -B -X utf8 -m "+spec.REVIEWER,
                                         input=key+"/"+k+" "+record["tests_sha256"],
                                         expected=encode(target),actual=encode(observed),artifact=pin)
                                  for k,(target,observed) in checks.items()})
        decision._check_item(path.parent.resolve(),key,rule,item)
        updated["items"][key] = item
    return updated


def main(spec):
    parser = argparse.ArgumentParser(description=spec.__doc__)
    for flag in ("client-repair","task-runs","review","tests"):
        parser.add_argument("--"+flag,nargs=2,required=True)
    parser.add_argument("--regression",nargs=2)
    parser.add_argument("--audit-log",nargs=2)
    parser.add_argument("--runner-id")
    parser.add_argument("--output",type=Path,required=True)
    args = parser.parse_args()
    path = Path(args.review[0]).resolve(strict=True)
    artifact = args.output.with_suffix(".observations.json")
    require(args.output.parent.resolve()==path.parent and not args.output.exists() and not artifact.exists(),
            "choose an unused output beside the partial ledger")
    args.op,args.template = "inspect",False
    args.task_repair = args.repaired = args.rerun = None
    report = evaluate(args)
    sheet = decision._read(path,args.review[1])
    record = build_record(spec,report,args.tests)
    verify(spec,record,report)
    pin = write(artifact,record)
    updated = populate(spec,sheet,report,artifact,pin)
    pending = sorted(k for k,r in record["results"].items() if "gap" in r)
    print(encode(dict(populated=sorted(set(record["results"])-set(pending)),pending=pending,observations_sha256=pin,
                      partial_sha256=write(args.output,updated),acceptance="open")))
