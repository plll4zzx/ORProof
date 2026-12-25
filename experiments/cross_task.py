"""Frozen implementation controls. The task-only proposer is scripted, never scored as an Agent."""
import argparse
import json
import platform
from importlib.metadata import version
from pathlib import Path
from random import Random

from core.math import identity, load
from core.semantics import read
from formal import kernel
from orproof.cost import Ledger
from orproof.driver import check, save, study
from experiments import reviewed_package as pkg
from checks.study import inventory, PIN

DATA = pkg.BASE.parents[1]/"examples/p7/audit"
BUDGET = dict(fuel=100000,limit=1,timeout_ms=10000)
KNOWN = dict(residual=("dynamic","ResidualProof",[3,6],12),
             complement=("shift","ComplementProof",[8],20))


def draw(seed):
    rng = Random(seed)
    return json.dumps(dict(schema="orproof.fixed.v1",unit="units",quantifier="fixed_all",
        coverage="complete",guarantee="optimal",direction="minimize",constant=2,
        variables=[dict(name=n,lo=0,hi=6) for n in ("east","west","south")],
        objective=rng.sample(range(1,10),3),scenarios=[dict(name="network",rows=[
            dict(rule="service",sense="ge",coefficients=[2,1,3],rhs=rng.randint(11,18)),
            dict(rule="capacity",sense="le",coefficients=[1,2,1],rhs=rng.randint(7,11))])]),
        sort_keys=True).encode("ascii")


def construct(raw):
    """Lower all scenarios jointly, without a reference solution or prior program."""
    task = read(raw)
    variables = task["variables"]
    names = [f"z{i}" for i in range(len(variables))]
    lines = ["program v1","algorithm Joint() implements host",
             "  solve integer("+", ".join(names)+")"]

    def emit(op,values):
        lines.append("    "+op+"("+", ".join(map(str,values))+")")

    emit(task["direction"],task["objective"])
    for i,v in enumerate(variables):
        unit = [int(i==j) for j in range(len(names))]
        emit("ge",unit+[v["lo"]])
        emit("le",unit+[v["hi"]])
    for scenario in task["scenarios"]:
        for r in scenario["rows"]:
            emit(r["sense"],r["coefficients"]+[r["rhs"]])
    emit("offset",[task["constant"]])
    lines.append("  recover "+", ".join(v["name"]+" = "+z for v,z in zip(variables,names)))
    return "\n".join(lines)+"\n"


def freeze():
    lean = kernel.lake(kernel.ROOT,"env","lean","--version")
    lean.check_returncode()
    return dict(schema="m415.u12.v1",pin=PIN,inventory=inventory(),budget=BUDGET,
                lean=lean.stdout.strip(),python=platform.python_version(),z3=version("z3-solver"))


def trial(group,name,raw,out,prior):
    out.mkdir(parents=True)
    ledger = Ledger(BUDGET)
    row = dict(status="interrupted",group=group,task=name,agent="not_run",
               inputs={"A":"task_program_reviewed_proof","B":"task_program","C":"task"}[group])
    try:
        (out/"task.json").write_bytes(raw)
        if group=="C":
            ledger.switch("scripted_research")
            source = construct(raw)
            ledger.switch("overhead")
        else:
            source = (DATA/(KNOWN[name][0]+".orp")).read_text()
            if group=="B":
                source = "".join(line for line in source.splitlines(True) if not line.startswith("lemma "))
        (out/"program.orp").write_text(source)
        if prior:
            for f in ("task.json","program.orp"):
                check((prior/f).read_bytes()==(out/f).read_bytes(),"changed trial input")
        ledger.switch("session")
        result = study(raw,source,out/"session",receipt=prior/"session" if prior else None,**BUDGET)
        ledger.switch("overhead")
        row.update(report=identity("trial",result),source=result["source"],input=result["input"],
                   objective=result.get("objective"),issue=result.get("issue"))
        passed = result["status"]=="instance_checked"
        if group=="A":
            ledger.switch("reference_proof")
            _,proof,point,value = KNOWN[name]
            args = raw,[pkg.BASE/"Residual.lean",pkg.BASE/(proof+".lean")],point,value
            scope,_,_ = pkg.prepare(*args)
            ref = pkg.replay(*args,identity(pkg.SCHEMA,scope),out/"reference")
            row.update(reference=ref["pin"],audit=ref["status"])
            if prior:
                for f in ("Replay.lean","scope.json","report.json"):
                    check((prior/"reference"/f).read_bytes()==(out/"reference"/f).read_bytes(),
                          "changed reference")
            expected = {v["name"]:x for v,x in zip(read(raw)["variables"],point,strict=True)}
            passed = passed and ref["status"]=="accepted" and result["point"]==expected and result["objective"]==value
        row["status"] = "checked" if passed else "open"
        return row
    finally:
        save(out/"cost.json",ledger.finish(row["status"],agent="not_run",research_ns=None))


def run(lock,seed,out,replay=None):
    check(identity("freeze",lock)==identity("freeze",freeze()),"changed freeze")
    out.mkdir(parents=True)
    save(out/"freeze.json",lock)
    tasks = {n:(DATA/(n+".json")).read_bytes() for n in KNOWN}
    tasks["draw"] = draw(seed)
    rows = {}
    for group in ("C","B","A"):
        for name,raw in tasks.items():
            key = group+"-"+name
            if name=="draw" and group!="C":
                rows[key] = dict(group=group,task=name,status="not_supplied")
                continue
            rows[key] = trial(group,name,raw,out/key,replay/key if replay else None)
    check(identity("freeze",lock)==identity("freeze",freeze()),"changed inventory")
    report = dict(freeze=lock,seed=seed,rows=rows,agent="not_run",independent=False,
                  unattributed=["agent_research","independent_transfer"])
    if replay:
        check(identity("freeze",load(replay/"freeze.json"))==identity("freeze",lock) and
              identity("u12",load(replay/"report.json"))==identity("u12",report),"changed evidence")
    save(out/"report.json",report)
    costs = {}
    for key,row in rows.items():
        if row["status"]=="not_supplied":
            continue
        outer = load(out/key/"cost.json")
        inner = load(out/key/"session/cost.json")
        check(inner["inventory"]==lock["inventory"] and
              inner["budgets"]==dict(BUDGET,depth=None),"incomparable session")
        phases = outer["exclusive_ns"].copy()
        # Replace the inclusive session interval. Retain wrapper overhead once.
        phases["overhead"] += phases.pop("session")-inner["elapsed_ns"]
        for phase,ns in inner["exclusive_ns"].items():
            phases[phase] = phases.get(phase,0)+ns
        check(sum(phases.values())==outer["elapsed_ns"],"cost mismatch")
        costs[key] = dict(inner,exclusive_ns=phases,elapsed_ns=outer["elapsed_ns"],
                          trial_status=row["status"])
    save(out/"costs.json",costs)
    for name in KNOWN:
        a,b,c = [rows[g+"-"+name] for g in "ABC"]
        if len({r["objective"] for r in (a,b,c)})!=1 or b["source"]==c["source"]:
            return False
    return all(r["status"] in ("checked","not_supplied") for r in rows.values())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--freeze",required=True,type=Path)
    parser.add_argument("--seed",type=int)
    parser.add_argument("--output",type=Path)
    parser.add_argument("--replay",type=Path)
    args = parser.parse_args()
    if args.seed is None and not args.output and not args.replay:
        save(args.freeze,freeze())
    elif args.seed is None or not args.output:
        parser.error("supply both --seed and --output")
    else:
        raise SystemExit(0 if run(load(args.freeze),args.seed,args.output,args.replay) else 1)


if __name__ == "__main__":
    raise SystemExit(main())
