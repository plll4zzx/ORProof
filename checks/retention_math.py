"""Fresh resource and Lean observations for e66ab50, bound to its own 25 task records."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

from . import frozen_cost as cost, frozen_terms as terms, retention_candidate as rc
from .acceptance import decision, oracle
from .acceptance.oracle import identity, require
from .layer_review import same, write


def transcript(root):
    rows = oracle.pinned_bundle(rc.BASE/"tasks.zip",rc.BUNDLE)
    rc.verify_tasks(root,rows)
    return rows


def measure():
    attempts = {}
    for name in cost.TASKS:
        attempts[name] = {}
        for mode in cost.MODES:
            with rc.checkout() as (root,_):
                proc = subprocess.run([sys.executable,"-I","-B","-X","utf8",str(cost.PROBE),name,mode],
                                      cwd=root,capture_output=True,timeout=300)
                require(proc.returncode==0 and not proc.stderr,"failed measurement "+name+"/"+mode)
                attempts[name][mode] = json.loads(proc.stdout,object_pairs_hook=decision._unique)
    return dict(commit=rc.COMMIT,tasks=rc.TASKS,source=cost.sources(),attempts=attempts)


def costs(root, archive, record):
    same([record[k] for k in ("commit","tasks","source")],[rc.COMMIT,rc.TASKS,cost.sources()],"cost sources")
    attempts = record["attempts"]
    same(sorted(attempts),sorted(cost.TASKS),"cost roster")
    result = {}
    environment = set()
    for name in cost.TASKS:
        task = archive[name]
        spec,_ = oracle.inputs(root,name)
        same(sorted(attempts[name]),sorted(cost.MODES),"cost modes")
        result[name] = {}
        for mode in cost.MODES:
            attempt = attempts[name][mode]
            environment.add(tuple(attempt[k] for k in ("platform","python","psutil")))
            same([attempt["name"],attempt["request"]],[name,identity("cost-input",[spec,task["changes"]])],"input")
            work = archive[name+("-run" if mode=="incremental" else "-replay")]["local_work"]
            same(len(attempt["rows"]),len(work),"revisions")
            result[name][mode] = []
            for i,row in enumerate(attempt["rows"]):
                idx = task["compiled"] if i else archive[name+"-index"]
                summary = cost.summarize(row,idx,work[i],name)
                proof = task["proof"]
                same(row["declarations"],sorted(proof["axioms"]),"declarations")
                expected = {k:proof[k] for k in ("point","objective","status","checked_points")}
                if not i and task["history"]:
                    expected["point"] = task["history"][0]["prior_exit"]["point"]
                same(row["conclusion"],expected,"original guarantee")
                same(row["toolchain"],proof["toolchain"],"Lean build")
                require(all(len(bytes.fromhex(row[k]))==32 for k in ("execution","proof")),"run hashes")
                if i==len(work)-1:
                    same(row["proof"],identity("proof",proof),"last proof")
                other = attempts[name]["incremental"]["rows"][i]
                for key in ("execution","proof","toolchain","conclusion","goals"):
                    same(row[key],other[key],"cold mismatch "+key)
                result[name][mode].append(summary)
    require(len(environment)==1 and all(next(iter(environment))),"runtime mismatch")
    return result


def proofs(tree,archive):
    """Rebuild against this export. The historic verifier has a different transcript and pin."""
    kernel,vector = terms.kernel,terms.vector
    packages,version,roots,env = terms.dependencies(tree)
    built = kernel.lake(tree/"formal","build","ORProof.VectorTask")
    require(built.returncode==0,"build frozen vector semantics")
    def check(code,names):
        proc = subprocess.run(["lean","--stdin"],input=code,cwd=tree,env=env,text=True,
                              capture_output=True,timeout=180)
        require(not proc.stderr,"Lean transport")
        status,axioms = kernel.audit_result(proc.returncode,proc.stdout,names)
        return status,axioms,proc.stdout
    data = terms.render(tree)
    same(sorted(data),sorted(["schedule","pack","schedule-longest","pack-swapped"]),"vector roster")
    modules = None
    failures = {}
    for name,rows in data.items():
        task = archive[name]
        docs = terms.documents(tree,name)
        spec,src = oracle.inputs(tree,name)
        oracle.linkage(tree,archive,name,spec)
        oracle.vectors(spec,src,task,name)
        same(len(rows),len(task["changes"])+1,"edit count")
        for i,row in enumerate(rows):
            idx = task["compiled"] if i else archive[name+"-index"]
            for k in ("task","revision","program"):
                same(row[k],idx[k+"_ref"],"frozen "+k)
            report = row["domains"]
            same([report[k+"_ref"] for k in ("task","revision","instance","contract")],
                 [idx[k+"_ref"] for k in ("task","revision","instance","contract")],"domain binding")
            same(report["digest"],identity(report["schema"],{k:v for k,v in report.items() if k!="digest"}),"domain record")
            same([report["decisions"],row["decision"]["checked_points"]],[2**src["instance"]["n"]]*2,"decision box")
            same(row["producer"],kernel.digest(row["module"]),"original proof digest")
            if i==len(rows)-1:
                same(row["producer"],task["proof"]["module"],"archive module")
                for k in ("status","point","objective","optimum","benchmark","direction","source_check"):
                    same(row["decision"][k],task["proof"][k],"archived "+k)
            combined = terms.compose(row,docs)
            names = [*row["names"],*terms.AUDITS]
            status,axioms,log = check(combined,names)
            require(status=="accepted" and kernel.valid_audit(names,axioms),"domain and order "+name+" "+status)
            current = terms.inventory(log,roots)
            if modules is None:
                modules = current
            same(current,modules,"same compiled dependencies")
            if name=="schedule" and not i:
                sites = vector.literal_sites(report)
                fewer = vector.literal_sites(dict(report,goals=report["goals"][:-1]))
                for label,old,new in (("omitted",sites,fewer),("short_circuit",'(.binary "and" (.lit 0) badIndex)',
                                       '(.binary "and" (.lit 1) badIndex)')):
                    same(combined.count(old),1,"mutation point")
                    altered = combined.replace(old,new)
                    bad,_,output = check(altered,names)
                    require(bad=="forbidden_axiom" and "error: tactic 'decide' proved that the proposition" in output
                            and "is false" in output.splitlines() and "ORPROOF_FORBIDDEN sorryAx" in output,
                            "negative kernel review")
                    failures[label] = dict(module=kernel.digest(altered),status=bad,failed_decision=True)
            row.pop("module")
            row.update(combined=kernel.digest(combined),axioms=axioms)
    same(packages,vector.packages(vector.BRIDGE),"package drift")
    return dict(commit=rc.COMMIT,tasks=rc.TASKS,checker=terms.sources(),packages=packages,
                version=version,modules=modules,proofs=data,refusals=failures)


COST = "53123325f9ffff2a1cf0a344483a0c9fb41284dd9bf660c449c72e5accce49f7"
TERMS = "f913c6f5dc879187debf7669efc456888fcc8d77f82e25bbdb6436648e669c8d"


def compare(record,fresh):
    same([record[k] for k in ("commit","tasks","checker")],[rc.COMMIT,rc.TASKS,terms.sources()],"proof sources")
    same(record,fresh,"fresh Lean review")
    same(sorted(record["refusals"]),["omitted","short_circuit"],"counterchecks")
    for row in record["refusals"].values():
        require(row["status"]=="forbidden_axiom" and row["failed_decision"] is True,"negative check")
    rows = [row for group in record["proofs"].values() for row in group]
    require(len(rows)==len({row["revision"] for row in rows})==6,"revision roster")
    for row in rows:
        names = [*row["names"],*terms.AUDITS]
        require(len(names)==len(set(names)) and terms.kernel.valid_audit(names,row["axioms"]),"declarations")
    return dict(revisions=len(rows),packages=len(record["packages"]),modules=len(record["modules"]),
                declarations=sum(len(row["axioms"]) for row in rows),refusals=record["refusals"])


def review():
    with rc.checkout() as (tree,_):
        archive = transcript(tree)
        runs = costs(tree,archive,decision._read(rc.BASE/"cost.json",COST))
        proof = compare(decision._read(rc.BASE/"terms.json",TERMS),proofs(tree,archive))
    return dict(schema="orproof.retention-math.v1",commit=rc.COMMIT,tasks=rc.TASKS,acceptance="open",
                evidence=dict(cost=COST,terms=TERMS),proof=proof,runs=runs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--capture-cost",type=Path)
    action.add_argument("--capture-terms",type=Path)
    action.add_argument("--review",type=Path)
    args = parser.parse_args()
    if args.capture_cost:
        record = measure()
        pin = write(args.capture_cost,record)
        with rc.checkout() as (tree,_):
            costs(tree,transcript(tree),record)
    elif args.capture_terms:
        with rc.checkout() as (tree,_):
            pin = write(args.capture_terms,proofs(tree,transcript(tree)))
    else:
        pin = write(args.review,review())
    print(json.dumps(dict(commit=rc.COMMIT,acceptance="open",sha256=pin)))


if __name__=="__main__":
    main()
