"""Organizer-only review of a frozen public study and developer-supplied repairs.

The sheet checks identities and disclosure, not mathematical truth. Mathematical
claims come from fresh machine_trial audits and their kernel replays.
"""
import argparse
import json
from pathlib import Path
import re

from formal import kernel
from orproof import packing
from orproof.packing_search import encoded, write
from tests.p7 import machine_study as study, machine_trial as trial
from tests.p7.machine_controls import study_cases


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read(path, pin=None):
    payload = path.read_bytes()
    if pin is not None:
        require(packing.digest(payload)==pin,"digest mismatch: "+str(path))
    return json.loads(payload,object_pairs_hook=packing.unique)


def disclosure(doc, arm, reference, failure=None):
    base = {"common","model","arm","seed","remaining_seconds"}
    if arm=="C":
        require(set(doc)==base,"extra material in C")
    elif arm in ("A","B"):
        require(set(doc)==base|{"given"},"extra material in A/B")
        if arm=="A":
            require(doc["given"]==reference,"wrong reference")
        else:
            src = study.skeleton(reference["source"])
            require(doc["given"]==dict(source=src) and
                    not re.search(r"\b(invariant|decreases|lemma|ensures|requires)\b",src),
                    "algorithm packet includes extra material")
    else:
        require(set(doc)==base|{"feedback","initial","remaining_attempts"} and
                doc["remaining_attempts"]==2 and doc["initial"]==reference,"unequal starting point")
        expected = dict(passed=False,upper=failure["upper"],lower=None)
        if arm=="detailed":
            expected.update(location=failure["first_failure"],status=failure["status"],
                            missing=failure["optimal"]["missing"])
        require(doc["feedback"]==expected,"unexpected feedback")


def control(folder, row, raw, ref, *, parent=None):
    # Compare durable replay artifacts. Wall-clock timings legitimately differ.
    reports = []
    for tag in ("initial","cold"):
        path = folder/tag
        req = read(path/"request.json",row["request"])
        require(req==dict(model=packing.digest(raw),contract="optimal",protocol=trial.protocol(),
                          submission=ref,parent=parent) and (path/"input.mps").read_bytes()==raw
                and (path/"program.orp").read_bytes()==ref["source"].encode(),
                "request changed")
        r = read(path/"report.json")
        r.pop("seconds")
        require(r["request"]==row["request"] and r["parent"]==parent and
                r["model"]==req["model"] and r["artifacts"]==trial.artifacts(path),
                "different artifacts")
        reports.append(r)
    a,b = reports
    require(a==b,"cold report drift")
    run = trial.execute(raw,ref["source"])
    require(a["program"]==run[2].id and a["runtime"]==run[-1]["status"],"different program or outcome")
    if row["arm"]=="counterexample":
        record = run[-1]
        require(record["status"]=="counterexample" and record["exit"]["reason"]=="infeasible_point"
                and a["status"]=="execution_open" and a["runtime"]==record["status"]
                and a["first_failure"]=="execution" and a["upper"] is None and a["lower"] is None
                and "optimal" not in a and "feasibility" not in a
                and read(folder/"initial"/"execution.json",a["trace"])==record,
                "unexpected failure evidence")
        goals,_,code,names,_ = trial.violation_module(raw,run)
        bad = a["violation"]
        require(bad["status"]=="accepted" and bad["obligations"]==goals
                and bad["source"]==kernel.digest(code) and kernel.valid_audit(names,bad["axioms"]),
                "unverified row violation")
        for tag in ("initial","cold"):
            proof = folder/tag/"violation"
            log = (proof/"audit.log").read_text(encoding="utf8")
            require((proof/"Generated.lean").read_text(encoding="utf8")==code and
                    read(proof/"witness.json")==bad["witness"] and
                    trial.machine_violation.witness(log)==bad["witness"],"different violation evidence")
        return a
    mode = row["arm"]
    expected = {"A":"accepted","proof":"invalid_witness","algorithm":"open"}[mode]
    require(a["status"]==expected and a["upper"] is not None,"unexpected control outcome")
    if mode=="A":
        require(a["lower"]==a["upper"]==row["value"],"unclosed reference")
    else:
        require(a["lower"] is None and a["upper"]==row["upper"] and
                a["first_failure"]=="globalBound","unexpected failure site")
    path = folder/"initial"
    checked = a["optimal" if mode=="A" else "feasibility"]
    proof = path/("optimal" if mode=="A" else "upper")
    src = (proof/"Generated.lean").read_text(encoding="utf8")
    audit = checked["axioms"]
    target = dict(model=packing.digest(raw),kind="optimal" if mode=="A" else "upper",
                  value=trial.po.number(run[-1]["exit"]["objective"]))
    proposal = ref if mode=="A" else dict(parts=[],witnesses={})
    goals,missing,expected_source,names,_ = trial.linked_module(raw,target,proposal,run)
    require(not missing and goals==checked["obligations"] and target==checked["goal"] and
            target["value"]==a["upper"] and src==expected_source,"incorrect proof target")
    require(checked["status"]=="accepted" and kernel.digest(src)==checked["source"] and
            kernel.valid_audit(names,audit),"incomplete audit record")
    execution = read(path/"execution.json",a["trace"])
    require(execution==run[-1],"unexpected execution")
    control_index = read(path/"controls.json")
    require(control_index==dict(trial.trace_goals.outline(run[2],execution),model=a["model"],
                                revision=a["request"],program=run[2].id,trace=a["trace"]),
            "control index disagrees with the program or execution")
    a["evidence"] = evidence(checked,execution,src)
    a["evidence"]["controls"] = control_index
    return a


def evidence(checked, execution, source):
    """Index the actual emitted theorems. This is not a Lean proof parser.

    Dependencies name the premises used by this generator; the trusted checker
    is still Lean. Each event below is covered by the same concrete replay.
    """
    nodes = list(checked["obligations"])
    dependencies = {
        "translation": [],
        "answerBound": [],
        "completeRun": ["translation"],
        "onlyRun": ["completeRun"],
        "controlCatalog": ["translation"],
        "checkedVisits": ["translation","completeRun"],
        "controlCovered": ["completeRun","controlCatalog","checkedVisits","ORProof.SparseControl.bind"],
        "inputLink": ["translation","mapping"],
        "certifiedResult": ["resultFromBytes","inputLink","completeRun","answerBound",
                            "ORProof.SparseMachine.connect","controlCovered"],
    }
    for name,deps in dependencies.items():
        head = "theorem "+name+" : "
        require(source.count(head)==1,"ambiguous or missing declaration: "+name)
        claim,sep,_ = source.split(head,1)[1].partition(" :=")
        require(bool(sep),"missing statement")
        nodes.append(dict(name=name,depends=deps,claim=claim))
    seen = {"ORProof.SparseMachine.connect","ORProof.SparseControl.bind"}
    for node in nodes:
        require(node["name"] not in seen and set(node["depends"])<=seen,"invalid dependency")
        seen.add(node["name"])
    require(seen<=set(checked["axioms"]),"unaudited declaration")
    events = [dict(index=i,site=e["block"],procedure=e["procedure"],op=e["op"],
                   taken=e["taken"],rank=e.get("rank"),covered_by="controlCovered")
              for i,e in enumerate(execution["trace"]) if e["op"] in ("if","while")]
    return dict(goal=checked["goal"],source=checked["source"],nodes=nodes,events=events,
                scope="one_checked_execution",family="open")


def review(root, pin):
    plan = read(root/"plan.json",pin)
    reg = read(root/"registration.json",plan["registration"])
    common = reg["common"]
    # A later review tool may change the tree inventory. Never substitute a
    # new participant environment or sign this archive as a fresh execution.
    require(common["schema"]==study.SCHEMA and common["protocol"]==trial.protocol()
            and common["limits"]==study.LIMITS and common["seeds"]==list(study.SEEDS)
            and common["interface"]==study.INTERFACE and common["controller"]==
            packing.digest(Path(study.__file__).read_bytes().replace(b"\r\n",b"\n")),
            "incompatible registration")
    cases = list(study_cases())
    require(reg["reference"]=={k:[packing.digest(r),trial.digest(c)] for k,r,c in cases},
            "task set changed")
    rows = {(r["label"],r["arm"]):r for r in plan["controls"]}
    require(len(rows)==len(plan["controls"])==3*len(cases),"wrong control count")
    seen,summary = set(),[]
    for label,raw,ref in cases:
        study.check_model(raw)
        for mode in ("A","proof","algorithm"):
            row = rows[label,mode]
            src = ref if mode=="A" else study.first_failure(label,ref,mode)
            r = control(root/"organizer"/label/mode,row,raw,src)
            summary.append(dict(label=label,mode=mode,status=r["status"],lower=r["lower"],
                                upper=r["upper"],seconds=row["elapsed"],request=row["request"],
                                trace=r["trace"],evidence=r["evidence"],
                                first_failure=r.get("first_failure"),missing=r["optimal"]["missing"]))
            for seed in study.SEEDS:
                for arm in (("A","B","C") if mode=="A" else study.CONDITIONS):
                    suffix = arm if mode=="A" else mode+"/"+arm
                    key = f"{label}/{seed}/{suffix}"
                    doc = read(root/"packets"/key/"packet.json",plan["packets"][key])
                    seen.add(key)
                    spent = 0 if mode=="A" else row["elapsed"]
                    require(doc["model"]==raw.decode("ascii") and doc["common"]==common and
                            doc["arm"]==arm and doc["seed"]==seed and
                            doc["remaining_seconds"]==study.LIMITS["seconds"]-spent,
                            "identity or budget mismatch")
                    disclosure(doc,arm,src,r)
    require(seen==set(plan["packets"]),"unexpected packet index")
    return dict(plan=pin,registration=plan["registration"],packets=len(seen),
                matched_groups=2*len(cases)*len(study.SEEDS),controls=summary,
                participants=plan["participants"],isolation=plan["isolation"],
                independent=plan["independent"],scope="archive_consistency_only")


def omit_loop(source):
    """Ablate one top-level loop in a public fixture, preserving its initial state."""
    lines = source.splitlines(keepends=True)
    starts = [i for i,line in enumerate(lines) if line.startswith("  while ")]
    require(len(starts)==1,"expected exactly one top-level loop")
    start = starts[0]
    stop = start+1
    while stop<len(lines) and lines[stop].startswith("    "):
        stop += 1
    require(stop>start+1,"missing loop body")
    return "".join(lines[:start]+lines[stop:])


def repair(raw, ref, label, mode, out):
    """Run a prescribed repair under a new request with the failed parent."""
    out.mkdir(parents=True,exist_ok=False)
    if mode=="ablation":
        initial = dict(source=omit_loop(ref["source"]),parts=[],witnesses={})
        reason = "Restore the omitted loop and its certificate. Retain ties as well as changes."
    else:
        initial = study.first_failure(label,ref,mode)
        reason = ("Keep the identical decision procedure and restore its supplied certificate."
                  if mode=="proof" else
                  "Restore the reference decision rule, rerun it and supply its global proof.")
    write(out/"intervention.json",encoded(dict(origin="developer_reference",reason=reason)))
    chain = []
    parent = None
    for stage,proposal in (("failed",initial),("revised",ref)):
        folder = out/stage
        r = trial.audit(raw,proposal,folder/"initial",parent=parent)
        trial.cold(folder/"initial",folder/"cold",r["request"])
        record = read(folder/"initial"/"execution.json")
        chain.append(dict(request=r["request"],parent=parent,status=r["status"],
                          location=r.get("first_failure"),program=r["program"],trace=r["trace"],
                          shape=r["shape"],lower=r["lower"],upper=r["upper"],
                          events=[e for e in record["trace"] if e["op"] in ("if","while")],
                          point=record["output"]["point"]))
        parent = r["request"]
    a,b = chain
    require(a["status"]==("invalid_witness" if mode=="proof" else "open") and
            a["lower"] is None and a["location"]=="globalBound" and a["upper"] is not None
            and b["status"]=="accepted" and b["upper"]==b["lower"],"unexpected revision")
    if mode=="proof":
        require(a["program"]==b["program"] and a["trace"]==b["trace"] and
                a["upper"]==b["upper"],"proof repair changed execution")
    elif mode=="algorithm":
        require(a["program"]!=b["program"] and a["trace"]!=b["trace"] and
                a["point"]!=b["point"] and a["upper"]>b["upper"],"no decision improvement")
    else:
        require(a["shape"]!=b["shape"] and not any(e["op"]=="while" for e in a["events"]) and
                any(e["op"]=="while" and e["taken"] for e in b["events"]),"loop not exercised")
    result = dict(label=label,mode=mode,origin="developer_reference",chain=chain,
                  shape_changed=a["shape"]!=b["shape"],point_changed=a["point"]!=b["point"],
                  upper_decrease=a["upper"]-b["upper"])
    write(out/"chain.json",encoded(result))
    return result


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cmd = cli.add_subparsers(dest="action",required=True)
    audit = cmd.add_parser("review")
    audit.add_argument("root",type=Path)
    audit.add_argument("--expect",required=True)
    run = cmd.add_parser("repair")
    run.add_argument("label",choices=[k for k,_,_ in study_cases()])
    run.add_argument("mode",choices=("proof","algorithm","ablation"))
    run.add_argument("out",type=Path)
    a = cli.parse_args()
    if a.action=="review":
        print(json.dumps(review(a.root,a.expect),indent=2))
    else:
        cases = {k:(raw,ref) for k,raw,ref in study_cases()}
        print(json.dumps(repair(*cases[a.label],a.label,a.mode,a.out),indent=2))
