"""Index concrete control obligations. Only kernel replay certifies a visit."""
from pathlib import Path

from tests.p7.price_obligations import number

LIB = Path(__file__).resolve().parents[2]/"library/p7/SparseControl.lean"


def outline(program, record):
    procs = {proc.name:i for i,proc in enumerate(program.procedures)}
    sites,visits = [],[]
    for i,proc in enumerate(program.procedures):
        for pc,b in enumerate(proc.blocks):
            if b.op not in ("if","while"):
                continue
            _,args,yes,no = b.key()
            site = dict(proc=i,pc=pc,path=b.path,operation=b.op,guard=args[0],
                        yes=max(0,yes),no=max(0,no),origin="submitted_program")
            if b.op=="while":
                site.update(invariants=args[1],rank=args[2])
            sites.append(site)
    for index,e in enumerate(record["trace"]):
        if e["op"] not in ("while","if") or "taken" not in e:
            continue
        i = procs[e["procedure"]]
        pc = number(e["block"],True)
        b = program.procedures[i].blocks[pc]
        if type(e["taken"]) is not bool or b.op!=e["op"]:
            raise ValueError("invalid control visit")
        target = max(0,b.next if e["taken"] else b.alternate)
        visits.append(dict(index=index,proc=i,pc=pc,depth=number(e["depth"],True),
                           taken=e["taken"],target=target,
                           rank=number(e["rank"]) if b.op=="while" else None))
    return dict(scope="one_checked_execution",sites=sites,visits=visits)


def failed(record):
    """Only expose the failed condition on this submission, never a reference."""
    d = record.get("diagnostic",{})
    code = d.get("code")
    if code not in ("E_INVARIANT","E_RANK"):
        return {}
    info = dict(code=code,path=d["path"],index=len(record["trace"])-1,actual=d.get("actual"))
    if code=="E_INVARIANT":
        info["required"] = "invariant_true"
    else:
        prior = d.get("expected")
        info["required"] = "rank_nonnegative"
        if type(prior) is list and len(prior)==2 and type(prior[1]) is int:
            info.update(required="rank_nonnegative_and_decreasing",previous=prior[1])
    return info


def declarations(index):
    sites,visits = [],[]
    for s in index["sites"]:
        n = "some "+str(len(s["invariants"])) if "invariants" in s else "none"
        sites.append(f'⟨{s["proc"]},{s["pc"]},{s["yes"]},{s["no"]},{n}⟩')
    for v in index["visits"]:
        r = "none" if v["rank"] is None else f'some ({v["rank"]})'
        taken = "true" if v["taken"] else "false"
        visits.append(f'⟨{v["index"]},{v["proc"]},{v["pc"]},{v["depth"]},{taken},{v["target"]},{r}⟩')
    return f"""
def controlSites : List ORProof.SparseControl.Site := [{",".join(sites)}]
def controlVisits : List ORProof.SparseControl.Visit := [{",".join(visits)}]
theorem controlCatalog : ORProof.SparseControl.sites sourceMachine = controlSites := by
  rw [translation]
  first | decide +kernel | fail "ORPROOF_CONTROL_SITE_REJECTED"
theorem checkedVisits : ORProof.SparseControl.inspect sourceMachine observed = some controlVisits := by
  rw [translation]
  first | decide +kernel | fail "ORPROOF_CONTROL_VISIT_REJECTED"
theorem controlCovered : ORProof.SparseControl.Covered sourceMachine controlSites controlVisits :=
  ORProof.SparseControl.bind completeRun controlCatalog checkedVisits
run_cmd ORProof.audit `ORProof.SparseControl.bind
run_cmd ORProof.audit `controlCatalog
run_cmd ORProof.audit `checkedVisits
run_cmd ORProof.audit `controlCovered
"""
