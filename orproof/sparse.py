"""Sparse certificate frontend. Each mathematical claim is submitted to Lean."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter_ns
import tracemalloc

from core.math import fields, identity, loads
from core.wire import REPORT
from formal import kernel
from formal.family_parts import Session
from .driver import ROOT, check, inventory, save

SCHEMA = "orproof.sparse.v1"
LIB = ROOT/"library/p7/SparseDual.lean"
CHUNK = 128


def integer(v):
    check(type(v) is int,"expected integer")
    return v


def parse(raw,timeout=10000,costs=None,role='original'):
    doc = REPORT.parse(raw.decode("utf8"),"/sparse")
    fields(doc,"",("schema","domain","columns","rows","objective","certificate"))
    check(doc["schema"]==SCHEMA and doc["domain"] in ("LP","IP"),"sparse LP or IP")
    n = integer(doc["columns"])
    check(0<n<=1000000,"column count")

    def row(r):
        check(type(r) is list,"sparse row")
        for pair in r:
            check(type(pair) is list and len(pair)==2,"column and coefficient")
            check(0<=integer(pair[0])<=n and integer(pair[1])!=0,"column range or zero coefficient")
        check(len({j for j,_ in r})==len(r),"duplicate column")

    rows = doc["rows"]
    check(type(rows) is list and rows,"nonempty constraints")
    for r in [doc["objective"],*rows]:
        row(r)
    z = doc["certificate"]
    if z is None:
        start = perf_counter_ns()
        try:
            z = doc["certificate"] = propose(doc,timeout)
        finally:
            if costs is not None:
                costs[role+"_proposal"] = dict(elapsed_ns=perf_counter_ns()-start)
    check(type(z) is dict,"certificate")
    status = z.get("status")
    check(status in ("optimal","stopped","feasible","infeasible","unbounded"),"unsupported termination")
    keys = ["status"]
    if status!="infeasible":
        keys += ["point","value"]
    if status=="unbounded":
        keys += ["ray"]
    elif status!="feasible":
        keys += ["weights","bound"]
    if status in ("optimal","stopped"):
        keys += ["factor"]
        if doc["domain"]=="IP":
            keys += ["lower"]
    fields(z,"/certificate",keys)
    for key in keys:
        if key in ("point","ray","weights"):
            check(type(z[key]) is list and len(z[key])==(len(rows) if key=="weights" else n+1),key+" size")
            for v in z[key]:
                check(integer(v)>=0 or key!="weights","natural weight")
        elif key!="status":
            integer(z[key])
    return doc


def terms(r):
    return "["+",".join(f"({i},{a})" for i,a in r)+"]"


def lookup(values,offset=0):
    # Emit a balanced tree rather than linear list indexing per nonzero.
    if len(values)==1 or all(v==values[0] for v in values):
        return str(values[0])
    mid = len(values)//2
    return (f"(if i < {offset+mid} then "+lookup(values[:mid],offset)+
            " else "+lookup(values[mid:],offset+mid)+")")


class Modules:
    """Independent row proofs and a root importing precisely those row modules."""
    def __init__(self,doc):
        self.parts = []
        self.names = []
        self.doc = doc
        self.build()

    def add(self,source,names,parents=()):
        imports = "".join(f"import Part{k}\n" for k in parents)
        code = imports+source+"\n"+"".join(f"run_cmd ORProof.audit `{name}\n" for name in names)
        key = kernel.digest(code)
        self.names.extend(names)
        self.parts.append((dict(key=key,declarations=names,stage=names[0]),code))
        return key

    def modules(self,*_):
        yield from self.parts

    def build(self):
        doc = self.doc
        z,rows = doc["certificate"],doc["rows"]
        status = z["status"]
        ip = doc["domain"]=="IP"
        point = z.get("point")
        header = LIB.read_text(encoding="utf8")+"\nopen ORProof.SparseDual\n"+f"def dimension : Nat := {doc['columns']}\n"
        opts = "open ORProof.SparseDual\nset_option maxRecDepth 32000\nset_option maxHeartbeats 200000000\n"
        if point:
            header += "def candidate : Point := fun i => "+lookup(point)+"\n"
        base = self.add(header,["ORProof.SparseDual."+k for k in ("bound","rounded","impossible","join")])
        weights = z.get("weights",[0]*len(rows))
        blocks,parents = [],[]
        witness = "(show holds candidate [] = true from rfl)"
        for start in range(0,len(rows),CHUNK):
            name = f"rows{start}"
            blocks.append(name)
            data = ",".join(f"({weights[j]},{terms(rows[j])})" for j in range(start,min(start+CHUNK,len(rows))))
            code = opts+f"def {name} : Rows := [{data}]\n"
            goal = f"check{start}"
            if point:
                code += f"theorem {goal} : holds candidate {name} = true := by decide +kernel\n"
                witness = f"(join {witness} {goal})"
            else:
                code += f"theorem {goal} : {name}.length = {min(CHUNK,len(rows)-start)} := by decide +kernel\n"
            parents.append(self.add(code,[goal],[base]))
        code = opts+"def constraints : Rows := [] ++ "+" ++ ".join(blocks)+"\n"
        code += "def objective : Row := "+terms(doc["objective"])+"\n"
        names = []
        def theorem(name,statement,proof):
            nonlocal code
            code += f"theorem {name} : {statement} := {proof}\n"
            names.append(name)
        domain = str(ip).lower()
        if point:
            theorem("incumbent",f"valid {domain} constraints candidate ∧ dot candidate objective = ({z['value']})",
                    f"⟨⟨by decide +kernel, by decide +kernel, {witness}⟩, by decide +kernel⟩")
        if status=="unbounded":
            code += "def ray : Point := fun i => "+lookup(z["ray"])+"\n"
            theorem("unbounded","∀ t : Int, 0 ≤ t → valid "+domain+
                    " constraints (move candidate ray t) ∧ move candidate ray t 0 = candidate 0 ∧ "+
                    "dot (move candidate ray t) objective ≤ dot candidate objective - t",
                    "escape incumbent.1 (by decide +kernel) (by decide +kernel) (by decide +kernel)")
        elif status!="feasible":
            k,b = z.get("factor",0),z["bound"]
            obj = "[]" if status=="infeasible" else "objective"
            theorem("dual",f"cert constraints {obj} ({k}) ({b}) = true","by decide +kernel")
            if status=="infeasible":
                theorem("noSolution",f"∀ x, ¬valid {domain} constraints x",
                        f"impossible dual (by decide +kernel) {domain}")
            else:
                theorem("positive",f"(0 : Int) < ({k})","by decide +kernel")
                if ip:
                    lower = z["lower"]
                    theorem("globalBound",f"∀ x, valid true constraints x → ({lower}) ≤ dot x objective",
                            "rounded dual positive (by decide +kernel)")
                else:
                    theorem("globalBound",f"∀ x, valid false constraints x → ({b})*x 0 ≤ ({k})*dot x objective",
                            "fun x h => bound dual x h.2.2")
                if status=="stopped":
                    gap = (f"({lower} : Int) < dot candidate objective" if ip else
                           f"({b})*candidate 0 < ({k})*dot candidate objective")
                    theorem("openGap",gap,"by decide +kernel")
                if status=="optimal":
                    if ip:
                        theorem("optimal","∀ x, valid true constraints x → dot candidate objective ≤ dot x objective",
                                f"by intro x h; rw [incumbent.2]; exact Int.le_trans (show ({z['value']} : Int) ≤ ({lower}) by decide +kernel) (globalBound x h)")
                    else:
                        theorem("optimal","∀ x, valid false constraints x → dot candidate objective*x 0 ≤ dot x objective*candidate 0",
                                f"""by
  intro x h
  apply Int.le_of_mul_le_mul_left _ positive
  rw [← Int.mul_assoc, ← Int.mul_assoc, incumbent.2]
  have eq : ({k} : Int)*({z['value']}) = ({b})*candidate 0 := by decide +kernel
  rw [eq, Int.mul_right_comm]
  exact Int.mul_le_mul_of_nonneg_right (globalBound x h) (Int.le_of_lt incumbent.1.1)""")
        self.add(code,names,parents)


def propose(model,timeout):
    """Untrusted primal and dual candidates, including Farkas multipliers."""
    from fractions import Fraction
    from math import lcm
    import z3
    ip = model["domain"]=="IP"
    rows,cost = model["rows"],model["objective"]
    constructor = z3.Int if ip else z3.Real
    variables = {j:constructor(f"x{j}") for row in [cost,*rows] for j,_ in row if j}
    variables[0] = z3.IntVal(1)

    def dot(row):
        return sum((a*variables[j] for j,a in row),z3.IntVal(0))

    def rational(value):
        return Fraction(str(value)) if z3.is_int_value(value) else value.as_fraction()

    primal = z3.Optimize()
    primal.set(timeout=timeout)
    primal.add(*[dot(row)<=0 for row in rows])
    primal.minimize(dot(cost))
    result = primal.check()
    check(result in (z3.sat,z3.unsat),"primal unresolved")
    conflict = result==z3.unsat
    if not conflict:
        sol = primal.model()
        xs = [rational(sol.eval(variables.get(j,z3.IntVal(0)),model_completion=True))
              for j in range(model["columns"]+1)]
        den = lcm(*(x.denominator for x in xs))
        value = rational(sol.eval(dot(cost),model_completion=True))
        answer = dict(status="feasible",point=[int(x*den) for x in xs],value=int(value*den))

    prices = [z3.Real(f"w{i}") for i in range(len(rows))]
    sums = {} if conflict else dict(cost)
    for w,row in zip(prices,rows):
        for j,a in row:
            sums[j] = sums.get(j,0)+a*w
    dual = z3.Optimize()
    dual.set(timeout=timeout)
    dual.add(*[w>=0 for w in prices],*[a==0 for j,a in sums.items() if j])
    constant = z3.RealVal(0)+sums.get(0,0)
    if conflict:
        dual.add(constant>=1)
    else:
        dual.maximize(constant)
    outcome = dual.check()
    if outcome!=z3.sat:
        check(not conflict,"no linear infeasibility certificate")
        if outcome==z3.unsat:
            # Seek a homogeneous recession direction. Only Lean can grant the claim.
            variables[0] = z3.IntVal(0)
            direction = z3.Solver()
            direction.set(timeout=timeout)
            direction.add(*[dot(row)<=0 for row in rows],dot(cost)<=-1)
            if direction.check()==z3.sat:
                sol = direction.model()
                ray = [rational(sol.eval(variables.get(j,z3.IntVal(0)),model_completion=True))
                       for j in range(model["columns"]+1)]
                den = lcm(*(x.denominator for x in ray))
                answer.update(status="unbounded",ray=[int(x*den) for x in ray])
        return answer
    witness = dual.model()
    ws = [rational(witness.eval(w,model_completion=True)) for w in prices]
    factor = lcm(*(w.denominator for w in ws))
    bound = rational(witness.eval(constant,model_completion=True))
    proof = dict(weights=[int(w*factor) for w in ws],bound=int(bound*factor))
    if conflict:
        return dict(status="infeasible",**proof)
    lower = -(-bound.numerator//bound.denominator) if ip else bound
    answer.update(proof,factor=factor,status="optimal" if lower==value else "stopped")
    if ip:
        answer.update(lower=lower)
    return answer


class Meter(Session):
    """The byte cap charges only actual submissions, never cache hits."""
    def _compile(self,key,root,source,names):
        size = len(source.encode("utf8"))
        check(self.spent+size<=self.limit,"Lean source budget exhausted")
        self.spent += size
        self.calls += 1
        result = super()._compile(key,root,source,names)
        if result[0]!="accepted":
            (self.out/"failure.log").write_text(result[2],encoding="utf8")
        return result


def audit(session,doc,out,label,limit,costs,version):
    out.mkdir()
    session.limit,session.spent,session.calls,session.out = limit,0,0,out
    start = perf_counter_ns()
    parts = None
    tracing = tracemalloc.is_tracing()
    if not tracing:
        tracemalloc.start()
    try:
        parts = Modules(doc)
        status,axioms = session.audit(parts,"",parts.names,SCHEMA,version)
        check(status=="accepted","incomplete sparse audit")
        return dict(modules=[n["key"] for n,_ in parts.parts],axioms=axioms)
    finally:
        _,peak = tracemalloc.get_traced_memory()
        if not tracing:
            tracemalloc.stop()
        costs[label] = dict(elapsed_ns=perf_counter_ns()-start,python_peak_bytes=peak,
                            submitted_bytes=session.spent,compilations=session.calls,budget_bytes=limit,
                            reused=list(session.reused))
        for node,source in (parts.parts if parts else ()):
            (out/("Part"+node["key"]+".lean")).write_text(source,encoding="utf8")


def study(model,out,*,previous=None,projection=None,receipt=None,budget=16777216,timeout=10000):
    out = Path(out)
    out.mkdir(parents=True)
    costs = {}
    start = perf_counter_ns()
    report = dict(status="open",schema="orproof.sparse.report.v1",budget=budget,timeout_ms=timeout,
                  transfer="unclaimed")
    stage = "inventory"
    try:
        report["inventory"] = inventory()
        check(0<budget and 0<timeout<=3600000,"invalid budget")
        report["lean"] = version = kernel.build(kernel.ROOT)
        def read(path,role):
            with Path(path).open("rb") as stream:
                raw = stream.read(REPORT.size+1)
            check(len(raw)<=REPORT.size,"input too large")
            (out/(role+".json")).write_bytes(raw)
            report[role+"_source"] = identity(SCHEMA,raw.decode("utf8"))
            return parse(raw,timeout,costs,role)

        def evidence(doc,result):
            rows = doc["rows"]
            return dict(result,revision=identity(SCHEMA,doc),domain=doc["domain"],
                        columns=doc["columns"],rows=len(rows),checked_rows=len(rows),
                        nonzeros=sum(j!=0 for row in rows for j,_ in row),
                        certificate=doc["certificate"])

        stage = "original"
        doc = read(model,stage)
        with TemporaryDirectory() as temp:
            session = Meter(Path(temp),SCHEMA)
            if previous:
                stage = "parent"
                prior = read(previous,stage)
                audit(session,prior,out/stage,stage,budget,costs,version)
                report["parent"] = identity(SCHEMA,prior)
            stage = "incremental" if previous else "full"
            result = audit(session,doc,out/stage,stage,budget,costs,version)
        if previous:
            stage = "full"
            with TemporaryDirectory() as temp:
                cold = audit(Meter(Path(temp),SCHEMA),doc,out/stage,stage,budget,costs,version)
            check(result==cold,"incremental and full proof mismatch")
            report["cold_checked"] = True
        report["original"] = evidence(doc,result)
        if projection:
            stage = "projection"
            other = read(projection,stage)
            with TemporaryDirectory() as temp:
                trial = audit(Meter(Path(temp),SCHEMA),other,out/stage,stage,budget,costs,version)
            report["projection"] = evidence(other,trial)
        check(report["inventory"]==inventory(),"source drift")
        report["status"] = "certificate_checked"
        if receipt:
            stage = "replay"
            saved = Path(receipt)
            check(identity(SCHEMA,loads((saved/"report.json").read_text()))==identity(SCHEMA,report),"revision or proof mismatch")
            for path in out.rglob("*"):
                if path.is_file():
                    check(path.read_bytes()==(saved/path.relative_to(out)).read_bytes(),"artifact mismatch")
    except (OSError,ValueError,RuntimeError,ImportError,RecursionError,subprocess.SubprocessError) as exc:
        report.update(status="open",issue=dict(stage=stage,reason=str(exc)))
        if stage=="replay":
            report.pop("original",None)
            report.pop("projection",None)
    usage = dict(total_ns=perf_counter_ns()-start,phases=costs)
    try:
        import resource
        import sys
        # High-water marks across this process lifetime, not additive per phase.
        if sys.platform in ("darwin","linux"):
            unit = 1 if sys.platform=="darwin" else 1024
            usage["process_peak_rss_bytes"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*unit
            usage["child_peak_rss_bytes"] = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss*unit
    except ImportError:
        pass
    save(out/"cost.json",usage)
    save(out/"report.json",report)
    return report


def main(argv):
    parser = argparse.ArgumentParser(prog="python -m orproof sparse",description=__doc__)
    parser.add_argument("--model",type=Path,required=True)
    parser.add_argument("--previous",type=Path,help="parent sparse model, rebuilt in an empty session")
    parser.add_argument("--projection",type=Path,help="independent second model, no implicit lift")
    parser.add_argument("--receipt","--replay",type=Path)
    parser.add_argument("--budget",type=int,default=16777216,help="Lean source bytes per audit")
    parser.add_argument("--timeout",type=int,default=10000,help="milliseconds per Z3 proposal query")
    parser.add_argument("--out","--output",type=Path,required=True)
    opt = parser.parse_args(argv)
    if ROOT in opt.out.resolve().parents and ROOT/".tools" not in opt.out.resolve().parents:
        parser.error("use a new directory under .tools or outside the checkout")
    try:
        result = study(**vars(opt))
    except (OSError,ValueError) as error:
        parser.error(str(error))
    print(json.dumps({k:result[k] for k in ("status","issue","cold_checked") if k in result}))
    return 0 if result["status"]=="certificate_checked" else 2
