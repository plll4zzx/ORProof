"""Run and replay the three M2 revision comparisons on a pinned source tree."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

from checks import m1
from checks.trace import ROOT
from core.math import Diagnostic, identity, load, loads
from core.program import lower, replay, run
from formal.changes import Study, choice, compare, same, check
from frontends.program_text import parse
from frontends.task import compile_task, execute
from library.pack_trace import check as check_trace

SCHEMA = "orproof.m2-comparisons.v1"


CASES = (
    ("original","schedule",None), ("score","schedule","schedule-changes"),
    ("both","pick-fixed",None), ("delete","pick-fixed","pick-delete"),
    ("empty","pick-fixed","pick-empty"), ("any","pick-all",None),
    ("recursion","pack",None), ("boxes","pack-boxes",None), ("table","pack-table",None),
)
EDGES = {"score":"original","delete":"both","empty":"both","table":"boxes","boxes":"recursion"}


def collect(root, *, cold, progress=None):
    study = Study(cold=cold)
    rows, work = {}, {}
    def read(name):
        return load(root/"examples/tasks"/(name+".json"))
    for label, task, patch in CASES:
        current = compile_task(root,read(task))
        if patch:
            change, = read(patch)
            current = current.revise(change)
        row, effort = study.observe(current)
        if label=="table":
            text = (root/current.sources["program"]["path"]).read_text(encoding="utf8")
            row["trace_proof"] = check_trace(current, choice(row)["execution"], text)
        rows[label] = row
        work[label] = effort
        if progress:
            progress(label,row,effort)
    changes = {end:compare(rows[start],rows[end]) for end,start in EDGES.items()}
    changes["recursion_to_table"] = compare(rows["recursion"], rows["table"])
    return dict(records=rows, changes=changes),work


def information(root):
    """A disallowed edit and a direct program must both reject reading the future."""
    seed = compile_task(root, load(root/"examples/tasks/schedule-stream.json"))
    patch, = load(root/"examples/tasks/schedule-lookahead.json")
    try:
        seed.revise(patch)
    except Diagnostic as exc:
        check(exc.code=="E_VISIBILITY", "/visibility", "edit denied by information policy")
        refused = exc.record()
    else:
        raise ValueError("future-reading edit accepted")
    text = (root/seed.sources["program"]["path"]).read_text(encoding="utf8")
    source = parse(text)[0]
    statement = source["body"][4][4][1]
    check(statement[0]=="choose" and statement[4]=="machine", "/selector", "original scoring expression")
    statement[4] = patch["edits"][0]["expression"]
    changed = lower(seed.instance.problem,source)
    args = (seed.analysis,seed.instance)
    original = run(seed.revision.program,*args)
    bad = run(changed,*args)
    check(original["status"]=="execution_checked" and bad["status"]=="execution_error"
          and bad["diagnostic"]["code"]=="E_VISIBILITY" and not bad["commitments"]
          and "output" not in bad, "/visibility", "rejection before first commitment")
    replay(changed,*args,bad)
    return dict(change=patch,refusal=refused,original=original,direct=bad)


def allocations(root, cold):
    reports = {}
    for suffix, counts, common in (("ab",{"A":2,"B":1},0),("bc",{"B":1,"C":3},1)):
        manifest = load(root/("examples/tasks/periods-"+suffix+".json"))
        row = execute(root,manifest,[],prove=True,cold=cold)
        proj, proof = row["execution"]["projection"],row["proof"]
        check(proj["quantifier"]=="exists_fixed_forall" and proj["individual"]==counts
              and proj["common"]==common and proj["checked"]==1000 and proof["status"]=="proved"
              and proof["scope"]=="original_common_feasibility" and proof["checked_points"]==27
              and proof["publication"]=="withheld" and proof["business_optimality"]=="open",
              "/allocation","individual and common decisions under fixed quantification")
        reports[suffix] = dict(report=row, forall_exists=all(proj["individual"].values()),
                               exists_forall=bool(proj["common"]))
    return reports


def evaluate(snapshot, warm, cold):
    """Apply fixed acceptance conditions to freshly generated evidence, never a supplied report."""
    rows = snapshot["records"]
    edges = snapshot["changes"]
    expected = {key for key,_,_ in CASES}
    check(set(rows)==set(warm)==set(cold)==expected and set(edges)==set(EDGES)|{"recursion_to_table"},
          "/cases","all changes, controls and workloads")
    review = {}
    for key,row in rows.items():
        loc = row["local"]
        sites = {node["site"] for node in loc["goals"]}
        reused = set(edges[key]["local"]["reusable"]) if key in EDGES else set()
        for workload, is_cold in ((warm[key],False),(cold[key],True)):
            permitted = set() if is_cold else reused
            check(workload["revision"]==row["compiled"]["revision_ref"] and workload["cold"] is is_cold
                  and sorted(workload["reused"])==sorted(permitted)
                  and sorted(workload["rechecked"])==sorted(sites-permitted),
                  "/work/"+key,"observed reuse matches proof dependencies")
        leaf = choice(row)
        proof = leaf["proof"]
        review[key] = dict(action_scope=row["actions"], paths=len(row["paths"]),
                           selected=leaf["verdict"], all_permitted=row["verdict"],
                           objective=proof["objective"] if proof else None,
                           local=loc["status"], reused=len(reused), rechecked=len(sites-reused),
                           steps=leaf["cost"]["total"]["steps"])
        expected_status = {"empty":"failed","any":"refuted","delete":"refuted"}.get(key,"proved")
        local_status = {"empty":"open"}.get(key,"local_only")
        check(row["verdict"]==expected_status and loc["status"]==local_status and row["family"]=="open"
              and row["cost_theorem"]=="open", "/cases/"+key,"expected scope and verdict")

    # The score affects the default selector, not the set of permitted paths.
    def outcomes(label):
        return {tuple(p["execution"]["actions"]):p["proof"]["point"] for p in rows[label]["paths"]}
    score = edges["score"]
    score_paths = outcomes("score")
    check(rows["score"]["actions"]=="all" and len(score_paths)==4 and outcomes("original")==score_paths
          and not score["same_selected_point"] and len(score["local"]["changed"])==1
          and review["score"]["reused"]==14 and review["score"]["rechecked"]==1
          and any(site.endswith("#score") for site in score["local"]["changed"][0]["causes"]),
          "/score","same full domain and a rechecked stable selector")

    # Permanent deletion leaves a feasible but worse answer, or no action at all.
    def allowed(key):
        record, = [e for e in choice(rows[key])["execution"]["trace"] if e["op"]=="choose"]
        return record["allowed"]
    old, new = (choice(rows[key])["proof"] for key in ("both","delete"))
    check(rows["both"]["actions"]=="fixed" and allowed("both")==[0,1] and allowed("delete")==[0]
          and old["point"]=={"x":[0,1]} and new["point"]=={"x":[1,0]}
          and old["objective"]==new["optimum"]=={"rat":[2,1]} and new["objective"]=={"rat":[1,1]}
          and new["status"]=="refuted" and not edges["delete"]["same_selected_module"],
          "/delete","feasible decision and refuted optimality")
    check(allowed("empty")==[] and choice(rows["empty"])["execution"]["diagnostic"]["code"]=="E_NO_ACTION"
          and choice(rows["empty"])["proof"] is None and rows["empty"]["coverage"]=="open"
          and any(n["kind"]=="progress_or_fallback" and n["status"]=="open"
                  for n in rows["empty"]["local"]["goals"]), "/empty","no theorem after deadlock")
    check(rows["any"]["actions"]=="all" and rows["any"]["compiled"]["program_ref"]==
          rows["both"]["compiled"]["program_ref"] and choice(rows["any"])["verdict"]=="proved"
          and {tuple(p["execution"]["actions"]):p["verdict"] for p in rows["any"]["paths"]}==
          {(0,):"refuted",(1,):"proved"}, "/actions","default success cannot discharge all actions")

    # Check the global cover and the DP source/trace separately from the finite exit theorem.
    search = choice(rows["boxes"])
    box = search["execution"]["exit"]
    regions = search["proof"]["regions"]
    local = rows["boxes"]["local"]
    rules = local["frontier"]
    check(rules["status"]=="conditional" and rules["coverage"]=="open"
          and {b["op"] for b in rules["bindings"]}==
          {"frontier","visit","split","exclude","prune","finish","suspend"}
          and all(b["obligation"] in rows["boxes"]["compiled"]["goal_refs"]
                  and b["theorem"] in rules["axioms"] for b in rules["bindings"])
          and len(rules["axioms"])==15 and local["proved"]==21 and not local["pending"]
          and "ORProof.Frontier.total" in rules["axioms"] and rules["refinement"]=="open"
          and regions["status"]=="proved" and regions["scope"]=="instance_region_premises"
          and regions["subject"]==rows["boxes"]["compiled"]["subject_ref"]
          and regions["events"]==identity("box-events.v1",search["execution"]["output"]["certificate"]["events"])
          and regions["counts"]==dict(split=24,exclude=12,prune=11,visit=2)
          and len(regions["axioms"])==len(regions["goals"])==49,
          "/boxes/premises","local checks and independent numerical facts for every rule")
    check(box["coverage"]=="box_cover" and box["bounds"]=={"lower":15,"upper":15}
          and box["frontier_size"]==0 and box["conclusion"]=="optimal", "/boxes","closed global cover")
    trace = rows["table"]["trace_proof"]
    check(trace["status"]=="proved" and trace["guarantee"]=="optimal" and trace["event_count"]==370
          and trace["subject"]==rows["table"]["compiled"]["subject_ref"]
          and trace["source_binding"]=="canonical_lean" and trace["interpreter_family"]=="open"
          and trace["events"]==identity("execution.events.v1",choice(rows["table"])["execution"]["trace"]),
          "/table","checked table execution and restoration")
    for key in ("boxes","table","recursion_to_table"):
        edge = edges[key]
        check(edge["change"]=="replacement" and not edge["obligations"]["retained"]
              and not edge["local"]["reusable"] and edge["same_selected_point"]
              and edge["same_selected_module"], "/algorithm/"+key,"same exit with new program obligations")
    for key,kind,count in (("recursion","termination",4),("table","rank_decrease",5),("table","preserve",5)):
        matches = [g for g in rows[key]["local"]["goals"] if g["kind"]==kind and g["status"]=="proved"]
        check(len(matches)==count, "/algorithm/"+key, "all local descent or preservation implications")
    return review


def run_pass(root, cold):
    def progress(label, row, work):
        print(f"{'cold' if cold else 'warm'} {label} {row['verdict']}", file=sys.stderr, flush=True)
    snapshot, work = collect(root,cold=cold,progress=progress)
    snapshot["information"] = information(root)
    snapshot["allocations"] = allocations(root,cold)
    return dict(snapshot=snapshot,work=work)


def combine(version,warm,cold):
    snapshot = warm["snapshot"]
    check(same(snapshot,cold["snapshot"]), "/cold", "identical programs, paths, proof terms and costs")
    summary = evaluate(snapshot,warm["work"],cold["work"])
    return dict(schema=SCHEMA, version=version, status="matched", acceptance="open", summary=summary,
                evidence=snapshot, warm=warm["work"], cold=cold["work"],
                remaining=["frontier_runtime_refinement","general_runtime_refinement","cost_theorems",
                           "other_algorithm_classes","independent_safety_review"])


def cold_pass(pin):
    # No report or cached declarations enter the child. Only the external source pin is shared.
    proc = subprocess.run([sys.executable,"-B","-X","utf8","-m","checks.m2","cold","--expect",pin],
                          cwd=ROOT,stdout=subprocess.PIPE)
    check(proc.returncode==0,"/cold","successful independent process")
    return loads(proc.stdout.decode("utf8"))


def check_saved(report,version,digest):
    check(type(report) is dict and report.get("schema")==SCHEMA and same(report.get("version"),version)
          and identity(SCHEMA,report)==digest, "/report", "independently pinned evidence for this version")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("op",choices=("run","replay","cold"))
    parser.add_argument("--expect",required=True,help="externally retained source baseline")
    parser.add_argument("--report",type=Path)
    parser.add_argument("--digest",help="externally retained report digest for replay")
    args=parser.parse_args(argv)
    try:
        check((args.report is None)==(args.op=="cold") and (args.digest is not None)==(args.op=="replay"),
              "/arguments","new report for run, report and digest for replay")
        version=m1.prepare(args.expect)[0]
        saved=None
        if args.op=="replay":
            saved=load(args.report)
            check_saved(saved,version,args.digest)
        if args.op=="cold":
            result=run_pass(ROOT,True)
            check(m1.prepare(args.expect)[0]==version, "/version","stable cold source")
            print(json.dumps(result,ensure_ascii=True,separators=(",",":")))
            return 0
        if args.op=="run":
            check(not args.report.exists(),"/report","unused output outside the audited source")
        warm=run_pass(ROOT,False)
        report=combine(version,warm,cold_pass(args.expect))
        check(m1.prepare(args.expect)[0]==version, "/version","stable comparison source")
        if saved is not None:
            check(same(saved,report),"/report","full independent reconstruction")
        else:
            with args.report.open("x",encoding="utf8",newline="\n") as out:
                json.dump(report,out,sort_keys=True,separators=(",",":"))
                out.write("\n")
        print(json.dumps(dict(status="recorded" if saved is None else "replayed",
                              acceptance="open",digest=identity(SCHEMA,report),summary=report["summary"])))
        return 0
    except (OSError,ValueError,RuntimeError,Diagnostic,subprocess.TimeoutExpired,RecursionError) as exc:
        print(json.dumps(dict(status="rejected",reason=str(exc))))
        return 1


if __name__=="__main__":
    raise SystemExit(main())
