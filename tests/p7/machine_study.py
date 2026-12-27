"""Organizer for public, typed-execution trials. Never distribute its workspace."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
from time import perf_counter

from core.wire import MODULE
from orproof import packing, research
from orproof.packing_search import encoded, write
from tests.p7 import machine_trial as trial

SEEDS = (17,29,43)
LIMITS = dict(seconds=900,tokens=16384,threads=1,memory_bytes=4*1024**3,
              tool_calls=0,attempts=3,fuel=trial.FUEL)
CONDITIONS = ("fixed","minimal","detailed")
INTERFACE = """Minimize the supplied binary MPS exactly. Submit one JSON object with
source (single deterministic ORProof program v1 implementing host), parts,
witnesses, and a separate rationale. Do not supply x or its objective.
Inputs n, m, size=m*n are Nat. bias is Int. Zero-based vectors cost[n], a[size],
b[m] contain the objective, row-major coefficients and RHS of a*x <= b.
Rows are zero-based in declaration order, excluding the objective row.
G is negated, E gives positive then negative
direction. Each column appends its lower then upper bound row. Columns follow
first appearance. Output x is a vector of n binary integers.
When available, a violation identifies a zero-based expanded row, its original
row or variable name, side (L, G, E+ for excess, E- for deficit, lo or hi),
and the positive residual. It refutes that returned point only.
Use 2-space indentation, program v1, algorithm Name() implements host,
state name = expr, let, if/else, while ... invariant ... decreases ...,
update name[index] = expr, update name = expr, return x = expr,
fill(n, integer), zero-based indexing, + - * min max, == <= < and or.
The while guard, invariant and rank are checked on entry and on every revisit
including exit. The rank must be nonnegative and strictly decrease on revisits.
parts is a list of {form:[[index,integer],...],bound:integer} for linear lower
bounds. Index 0 is the constant, columns start at 1. Optional split is a form g:
supply both branches g<=0 and 1-g<=0. witnesses maps part0, part1, ... (or
part0Left and part0Right etc.) and globalBound to
{rows:[[rowIndex,nonnegativeWeight],...],scale:positiveInteger,numerator:integer,
weights:[positiveWeightForEachDependency]}. A part can optionally list uses,
distinct earlier part indices starting at zero. Both branches use these
dependencies in order. Without uses the local weights are []. globalBound
uses all parts not consumed by any other part in declaration order. For a split add
multiplier:nonnegativeInteger on its branch. Check exact cancellation of
scale*form - numerator + weighted row residuals + weighted (bound - part form)
and round numerator/scale up. globalBound uses the original objective including
bias and must reach the executed cost. Return a brief design rationale naming
your decision rule and its origin. Use only these materials and no tools."""
SCHEMA = "public-machine-study-v4"


def check_model(raw):
    # Fail closed on issuance and receipt. Never admit the worked example,
    # even if it was labelled as a study case or copied into a new packet.
    from tests.p7.machine_controls import study_cases, public_cases
    reserved = {data for name,data,_ in public_cases() if name=="choose1"}
    if not reserved or raw in reserved or not any(raw==data for _,data,_ in study_cases()):
        raise ValueError("model outside study")


def skeleton(source):
    bundle = dict(entry="Entry.orp",files={"Entry.orp":source})
    return research.algorithm(bundle)["files"]["Entry.orp"]


def frozen():
    return dict(schema=SCHEMA,protocol=trial.protocol(),
                controller=packing.digest(Path(__file__).read_bytes().replace(b"\r\n",b"\n")),
                version=research.version(),limits=LIMITS,seeds=list(SEEDS),interface=INTERFACE)


def project(report,condition):
    """Allow-list the only fields a participant can see from the private audit."""
    if condition not in CONDITIONS:
        raise ValueError("unknown condition")
    public = dict(passed=report["status"]=="accepted",lower=report["lower"],upper=report["upper"])
    if condition=="detailed" and not public["passed"]:
        info = report.get("optimal",{})
        public.update(location=report.get("first_failure","unknown"),
                      missing=info.get("missing",[]),status=report["status"])
        if "control_failure" in report:
            info = report["control_failure"]
            public["condition"] = {k:info[k] for k in ("code","index","required","actual","previous")
                                   if k in info}
        bad = report.get("violation",{})
        if (report["status"]=="execution_open" and report.get("runtime")=="counterexample"
                and bad.get("status")=="accepted" and "witness" in bad):
            public["violation"] = {k:bad["witness"][k] for k in ("index","name","side","residual")}
    return public


def first_failure(label,source,mode):
    candidate = deepcopy(source)
    if mode=="proof":
        candidate["witnesses"]["globalBound"]["numerator"] += 1
    elif mode=="algorithm":
        # Inject a valid but unhelpful decision and withhold all proof material.
        edit = {"choose":("cost[i] < cost[best]","cost[best] < cost[i]"),
                "assignment":("cost[0] + cost[3] <= cost[1] + cost[2]",
                              "cost[1] + cost[2] <= cost[0] + cost[3]"),
                "cover":("update v[best] = 0","update v[best] = 1")}
        a,b = edit[label[:-1]]
        if candidate["source"].count(a)!=1:
            raise ValueError("unmatched injection")
        candidate = dict(source=candidate["source"].replace(a,b),parts=[],witnesses={})
    else:
        raise ValueError("unknown failure")
    return candidate


def packet(common,raw,seed,arm,given,*,report=None,spent=0):
    check_model(raw)
    if seed not in SEEDS or arm not in ("A","B","C",*CONDITIONS):
        raise ValueError("invalid cell")
    item = dict(common=common,model=raw.decode("ascii"),seed=seed,arm=arm,
                remaining_seconds=LIMITS["seconds"]-spent)
    if arm=="A":
        item["given"] = given
    elif arm=="B":
        item["given"] = dict(source=skeleton(given["source"]))
    elif arm in CONDITIONS:
        item.update(initial=given,feedback=project(report,arm),remaining_attempts=LIMITS["attempts"]-1)
    return item


def emit(out,plan,path,item):
    folder = out/"packets"/path
    folder.mkdir(parents=True,exist_ok=False)
    write(folder/"packet.json",encoded(item))
    plan[path] = trial.digest(item)


def verified(out,raw,candidate):
    t = perf_counter()
    r = trial.audit(raw,candidate,out/"initial")
    c = trial.cold(out/"initial",out/"cold",r["request"])
    if c["status"]!=r["status"]:
        raise ValueError("unstable result")
    return r,perf_counter()-t


def prepare(out):
    from tests.p7.machine_controls import study_cases
    cases = list(study_cases())
    for _,raw,_ in cases:
        check_model(raw)
    if len({raw for _,raw,_ in cases})!=len(cases):
        raise ValueError("duplicate task")
    common = frozen()
    out.mkdir(parents=True,exist_ok=False)
    # Freeze before building any reference or revealing any packet.
    settings = dict(common=common,reference={k:[packing.digest(raw),trial.digest(c)]
                                           for k,raw,c in cases},conditions=list(CONDITIONS),
                    errors=["proof","algorithm"],origin="developer_injected",
                    evaluation="public_only",accounting="external_runner_required")
    write(out/"registration.json",encoded(settings))
    plan,rows = {},[]
    for label,raw,reference in cases:
        report,elapsed = verified(out/"organizer"/label/"A",raw,reference)
        if report["status"]!="accepted" or elapsed>LIMITS["seconds"]:
            raise ValueError("reference did not clear the release gate: "+label)
        for seed in SEEDS:
            for arm in ("A","B","C"):
                emit(out,plan,f"{label}/{seed}/{arm}",packet(common,raw,seed,arm,reference))
        rows.append(dict(label=label,arm="A",request=report["request"],elapsed=elapsed,
                         value=report["upper"],shape=report["shape"]))
        for mode in settings["errors"]:
            candidate = first_failure(label,reference,mode)
            failed,spent = verified(out/"organizer"/label/mode,raw,candidate)
            expected = "open" if mode=="algorithm" else "invalid_witness"
            if (failed["status"]!=expected or failed["upper"] is None or failed["lower"] is not None
                    or spent>=LIMITS["seconds"] or
                    (mode=="algorithm" and failed["upper"]<=report["upper"]) or
                    (mode=="proof" and failed.get("first_failure")!="globalBound")):
                raise ValueError("unexpected initial state: "+label+" "+mode)
            rows.append(dict(label=label,arm=mode,request=failed["request"],elapsed=spent,
                             status=failed["status"],upper=failed["upper"],site=failed["first_failure"]))
            for seed in SEEDS:
                for arm in CONDITIONS:
                    path = f"{label}/{seed}/{mode}/{arm}"
                    emit(out,plan,path,packet(common,raw,seed,arm,candidate,report=failed,spent=spent))
        print(label,"released",flush=True)
    if frozen()!=common:
        raise ValueError("environment drift")
    summary = dict(registration=trial.digest(settings),packets=plan,controls=rows,
                   participants="not_submitted",isolation="not_attested",independent="unverified")
    write(out/"plan.json",encoded(summary))
    print("plan",trial.digest(summary),flush=True)


def load_packet(path,pin):
    payload = path.read_bytes()
    if packing.digest(payload)!=pin:
        raise ValueError("packet mismatch")
    doc = json.loads(payload,object_pairs_hook=packing.unique)
    if doc["common"]!=frozen():
        raise ValueError("version or interface changed")
    check_model(doc["model"].encode("ascii"))
    return doc


def check_candidate(doc,submission):
    if doc["arm"]=="A" and submission!=doc["given"]:
        raise ValueError("changed reference")
    if doc["arm"]=="B" and skeleton(submission["source"])!=doc["given"]["source"]:
        raise ValueError("changed algorithm")
    if doc["arm"]=="fixed" and submission["source"]!=doc["initial"]["source"]:
        raise ValueError("fixed algorithm changed")


def submit(packet_path,pin,history,out):
    doc = load_packet(packet_path,pin)
    limit = doc.get("remaining_attempts",LIMITS["attempts"])
    if type(history) is not list or not 0<len(history)<=limit:
        raise ValueError("history outside attempt budget")
    out.mkdir(parents=True,exist_ok=False)
    spent = 0
    parent = trial.digest(doc.get("initial",{}))
    rows = []
    for i,entry in enumerate(history):
        trial.po.fields(entry,["candidate","rationale"])
        if type(entry["rationale"]) is not str or not entry["rationale"].strip():
            raise ValueError("missing design rationale")
        check_candidate(doc,entry["candidate"])
        if spent>=doc["remaining_seconds"]:
            raise ValueError("execution time exhausted")
        folder = out/str(i)
        folder.mkdir()
        write(folder/"submission.json",encoded(entry))
        start = perf_counter()
        r = trial.audit(doc["model"].encode("ascii"),entry["candidate"],folder/"initial",parent=parent)
        trial.cold(folder/"initial",folder/"cold",r["request"])
        spent += perf_counter()-start
        if spent>doc["remaining_seconds"]:
            raise ValueError("execution time exhausted")
        public = project(r,doc["arm"] if doc["arm"] in CONDITIONS else "detailed")
        write(folder/"feedback.json",encoded(public))
        rows.append(dict(parent=parent,request=r["request"],entry=trial.digest(entry),
                         shape=r.get("shape"),trace=r.get("trace"),status=r["status"],
                         upper=r["upper"],lower=r["lower"],feedback=trial.digest(public)))
        parent = r["request"]
    report = dict(packet=pin,rows=rows,seconds=spent,resources="external_accounting_pending",
                  isolation="not_attested",attribution="undetermined")
    write(out/"result.json",encoded(report))
    return public


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cmd = cli.add_subparsers(dest="command",required=True)
    cmd.add_parser("prepare").add_argument("out",type=Path)
    run = cmd.add_parser("submit")
    for key in ("packet","history","out"):
        run.add_argument(key,type=Path)
    run.add_argument("--expect",required=True)
    args = cli.parse_args()
    if args.command=="prepare":
        prepare(args.out)
    else:
        print(json.dumps(submit(args.packet,args.expect,MODULE.load(args.history,"/history"),args.out)))
