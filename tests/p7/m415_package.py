"""Prepare a reviewed local Lean package and replay its original-task obligations."""
import argparse
from pathlib import Path

from core.math import identity
from core.semantics import lower
from formal import expected, kernel, vector
from formal.semantics import _literal
from tests.p7.m4_close import inventory
from tests.p7.research_matrix import check, save

BASE = kernel.ROOT.parent/"library/p7"
SCHEMA = "orproof.reviewed.recovery.v1"


def prepare(raw, paths, point, value, *, interface=None):
    """No Lean execution. Paths are supplied by the local reviewer, never from a receipt."""
    ir = lower(raw)
    solution = point is not None or value is not None
    check(solution or interface is not None,"supply a solution or a task requirement")
    if solution:
        check(type(point) is list and all(type(x) is int for x in point)
              and type(value) is int,"integer point and cost")
    generic = BASE/"Subproblem.lean"
    modules = [generic] if interface is None else [generic,interface]
    body,hashes,lines = vector._library([*modules,*paths])
    task = "readTask "+_literal(raw.decode("ascii"))
    header = "import ORProof.Semantics\n"
    check(body.startswith(header),"subproblem module header")
    source = header+"def target : ORProof.Semantics.Task := "+task+"\n"+body[len(header):]
    host = expected.Expectations()
    host.data("target","ORProof.Semantics.Task",task)
    goals = []
    if solution:
        answer = "["+",".join(map(str,point))+"]"
        statement = f"ORProof.Semantics.Claim target {answer} ({value})"
        host.theorem("checkedOriginal",statement)
        goals.append("checkedOriginal")
        source += f"""
theorem checkedOriginal : {statement} := by
  have point_eq : solution.point = ({answer} : ORProof.Semantics.Point) := by decide +kernel
  have cost_eq : ORProof.Semantics.cost target solution.point = ({value} : Int) := by decide +kernel
  have h := ORProof.Subproblem.original target solution
  rw [cost_eq, point_eq] at h
  exact h
run_cmd ORProof.audit `checkedOriginal
"""
    if interface is not None:
        host.theorem("extensionProof","requirement target")
        source += "run_cmd ORProof.audit `extensionProof\n"
        goals.append("extensionProof")
    source,names = host.attach(source,goals)
    scope = dict(schema=SCHEMA,inventory=inventory(),task=ir.contract.id,
                 interface=list(hashes)[1] if interface is not None else None,
                 input=kernel.digest(raw.decode("ascii")),modules=hashes,
                 order=list(hashes),point=point,cost=value,declarations=names,
                 source=kernel.digest(source))
    return scope,source,lines


def replay(raw,paths,point,value,pin,out,*,interface=None):
    scope,source,lines = prepare(raw,paths,point,value,interface=interface)
    check(identity(SCHEMA,scope)==pin,"reviewed package or task changed")
    out.mkdir(parents=True)
    save(out/"scope.json",scope)
    (out/"Replay.lean").write_text(source,encoding="utf8")
    status,axioms,log = kernel.audited_module(kernel.ROOT,source,scope["declarations"])
    (out/"lean.log").write_text(log,encoding="utf8")
    check(inventory()==scope["inventory"],"inventory drift")
    report = dict(pin=pin,status=status,axioms=axioms,scope=scope,
                  library_execution="host_reviewed",agent="not_run",family="open",
                  source_lines={i+3:row for i,row in enumerate(lines) if i})
    save(out/"report.json",report)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--task",type=Path,required=True)
    parser.add_argument("--interface",type=Path,help="reviewed requirement on the original task")
    parser.add_argument("--library",type=Path,nargs="+",required=True)
    parser.add_argument("--point",type=int,nargs="+")
    parser.add_argument("--cost",type=int)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--pin",help="digest from the separately reviewed preparation")
    args = parser.parse_args()
    if (args.point is None)!=(args.cost is None) or (args.point is None and not args.interface):
        parser.error("provide --point with --cost, --interface, or both")
    inputs = args.task.read_bytes(),args.library,args.point,args.cost
    if args.pin is None:
        scope,source,_ = prepare(*inputs,interface=args.interface)
        args.output.mkdir(parents=True)
        save(args.output/"scope.json",scope)
        (args.output/"Replay.lean").write_text(source,encoding="utf8")
        print(identity(SCHEMA,scope))
        return 0
    report = replay(*inputs,args.pin,args.output,interface=args.interface)
    print(report["status"])
    return 0 if report["status"]=="accepted" else 2


if __name__=="__main__":
    raise SystemExit(main())
