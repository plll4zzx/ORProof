"""Construct Lean formulas directly from original CAP data and binary branch choices."""
import argparse
import json
from math import lcm
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from checks.freeze import verify
from core.math import identity, load, scalar
from formal import kernel, vector
from tests.p7.evidence import compare, require
from tests.p7.facility import cap41, parse
from tests.p7.flow_proof import LIBRARY, term
from tests.p7.unweighted import PIN


def amount(q, unit):
    z = q*unit
    require(z.denominator == 1, "/unit", "amount is not an integer in these units")
    return int(z)


def rat(q):
    return scalar("Rat", q, "/bound")


def matrix(values, width):
    rows = ",".join(term(values[k:k+width]) for k in range(0,len(values),width))
    return f"fun j i => (([{rows}] : List Vec)[j]?.getD [])[i]?.getD 0"


def fn(values):
    return f"fun i => ({term(values)} : Vec)[i]?.getD 0"


def model(instance):
    p = dict(instance.parameters)
    m,n = p["m"],p["n"]
    fixed,cap = p["fixed"],p["capacity"]
    fees = [v/c for v,c in zip(fixed,cap)]
    unit = lcm(1,*(q.denominator for q in (*fees,*p["rate"])))
    fields = [str(m),str(n),fn(cap),fn([amount(v,unit) for v in fixed]),
              fn([amount(v,unit) for v in fees]),"fun _ => none",fn(p["demand"]),
              matrix([amount(v,unit) for v in p["rate"]],m),"1"]
    return unit,"def original : Model := ⟨"+", ".join("("+v+")" for v in fields)+"⟩"


def header(instance):
    body, library, _ = vector._library([LIBRARY, LIBRARY.with_name("Ship.lean")])
    unit, data = model(instance)
    return unit,library,("import ORProof.Audit\n"+body+
                         "\nopen Flow Ship\nset_option maxHeartbeats 32000000\n"
                         "set_option maxRecDepth 32000\n"+data+"\n")


def region(path):
    result = "original"
    for i,b in path:
        require(type(i) is int and i >= 0 and type(b) is int and b in (0,1),
                "/path", "invalid site or choice")
        result = f"({result}.branch {i} {str(bool(b)).lower()})"
    return result


def leaf(node, unit, tag):
    """A single original-model region, with no external network premise."""
    require(type(tag) is int and tag >= 0, "/tag", "natural leaf index")
    w = region(node["path"])
    cert,scale = node["certificate"],node["scale"]
    require(type(scale) is int and scale > 0 and unit % scale == 0, "/unit", "incompatible scale")
    root = f"leaf{tag}"
    if node["lower"] is None:
        inside = cert["cut"]
        require(all(type(v) is int and v >= 0 for v in inside),"/cut","natural indices")
        p = f"(fun i => if i ∈ ({term(inside)} : List Nat) then 1 else 0)"
        return f"theorem {root} (b : Int) : {w}.Lower b :=\n  Model.from_cut _ {p} _ (by decide +kernel) (by decide +kernel)"
    factor = unit//scale
    price = fn([v*factor for v in cert["potential"]])
    flow = term(cert["flow"])
    b = amount(rat(node["lower"]),unit)
    value = b-amount(rat(node["offset"]),unit)
    return (f"theorem {root} : {w}.Lower ({b}) :=\n"
            f"  Model.from_flow _ {flow} ({price}) ({value}) _\n    " +
            " ".join(["(by decide +kernel)"]*5))


def answer(instance,report,unit,tag):
    require(type(tag) is int and tag >= 0, "/tag", "natural trial index")
    decision = report["decision"]
    m = dict(instance.parameters)["m"]
    active = ",".join("true" if x else "false" for x in decision["active"])
    xs = matrix(decision["ship"],m)
    lo,hi = (amount(rat(report[k]),unit) for k in ("lower","upper"))
    name = f"result{tag}"
    raw = (f"def opens{tag} : Nat → Bool := fun i => ([{active}] : List Bool)[i]?.getD false\n"
           f"def ships{tag} : Matrix := {xs}\n"
           f"theorem {name} : original.Answer opens{tag} ships{tag} ({lo}) ({hi}) :=\n"
           f"  Model.answer _ _ _ _ _ bound{tag} (by decide +kernel) (by decide +kernel)\n")
    if lo == hi:
        raw += (f"theorem optimal{tag} : original.allowed opens{tag} ships{tag} ∧ "
                f"∀ a z, original.allowed a z → original.objective opens{tag} ships{tag} ≤ original.objective a z :=\n"
                f"  Model.best _ _ _ _ {name}\n")
        return raw,[name,f"optimal{tag}"]
    if hi <= 2*lo:
        raw += (f"theorem twice{tag} : original.allowed opens{tag} ships{tag} ∧ "
                f"∀ a z, original.allowed a z → original.objective opens{tag} ships{tag} ≤ 2*original.objective a z :=\n"
                f"  Model.twice _ _ _ _ _ {name} (by decide +kernel)\n")
        return raw,[name,f"twice{tag}"]
    return raw,[name]


def generate(instance, reports):
    """Rebuild the proof tree. Each leaf either supplies the advertised bound or proves a cut."""
    require(reports, "/reports", "empty study")
    unit, library, body = header(instance)
    names = ["Flow.optimal", "Flow.cut", "Ship.Model.projection", "Ship.Model.relaxation",
             "Ship.Model.lower", "Ship.Model.excluded", "Ship.Model.binary"]
    seen, leaves, roots, scope = {}, [], [], []
    for tag,report in enumerate(reports):
        require(report["scope"]["instance"] == instance.id, "/instance", "wrong original problem")
        nodes = report["nodes"]
        index = {tuple(map(tuple,row["path"])): i for i,row in enumerate(nodes)}
        require(len(index) == len(nodes), "/paths", "duplicate branch")
        parents = {p[:-1] for p in index if p}
        infeasible = report["lower"] is None
        b = "b" if infeasible else str(amount(rat(report["lower"]),unit))
        used, refs = set(), []

        def visit(path):
            require(path in index, "/paths", "missing branch")
            i = index[path]
            used.add(i)
            node = nodes[i]
            if path in parents:
                j = node["split"]
                require(type(j) is int and 0 <= j < dict(instance.parameters)["m"],
                        "/split","invalid branching decision")
                left = visit(path+((j,0),))
                right = visit(path+((j,1),))
                return f"(Model.binary {region(path)} {j} {b} {left} {right})"
            key = identity("ship-leaf",node)
            if key not in seen:
                seen[key] = len(leaves)
                leaves.append(leaf(node,unit,seen[key]))
            k = seen[key]
            refs.append([i,k])
            if node["lower"] is None:
                return f"(leaf{k} {b})"
            require(not infeasible, "/bound", "feasible leaf under infeasible root")
            return f"(Model.weaken _ _ {b} leaf{k} (by decide +kernel))"

        proof = visit(())
        require(len(used) == len(nodes), "/paths", "unreachable branch")
        binder = " (b : Int)" if infeasible else ""
        roots.append(f"theorem bound{tag}{binder} : original.Lower {b} :=\n  {proof}\n")
        names.append(f"bound{tag}")
        if infeasible:
            roots.append(f"theorem impossible{tag} : ∀ a z, ¬original.allowed a z := by\n"
                         f"  intro a z h\n  have := bound{tag} (original.objective a z + 1) a z h\n  omega\n")
            names.append(f"impossible{tag}")
        else:
            result, declarations = answer(instance,report,unit,tag)
            roots.append(result)
            names.extend(declarations)
        scope.append(dict(subject=identity("facility-flow",report),indices=refs,claim=names[-1]))
    names += [f"leaf{k}" for k in range(len(leaves))]
    audits = "".join(f"run_cmd ORProof.audit `{name}\n" for name in names)
    source = body+"\n".join(leaves)+"\n"+"\n".join(roots)+audits
    return source,names,dict(problem=instance.problem.id,instance=instance.id,library=library,
                             unit=unit,unique_leaves=len(leaves),reports=scope)


def check_large(source, names):
    """Use the pinned Lake environment with a longer timeout for the combined tree."""
    env = os.environ.copy()
    binary = "lake"
    if os.name == "nt" and kernel.PORTABLE.is_dir():
        env["PATH"] = str(kernel.PORTABLE)+os.pathsep+env["PATH"]
        binary = str(kernel.PORTABLE/"lake.exe")
    with TemporaryDirectory(dir=kernel.ROOT/".lake") as work:
        file = Path(work)/"Shipping.lean"
        file.write_bytes(source.encode("utf8"))
        run = subprocess.run([binary,"env","lean","-j2",str(file.relative_to(kernel.ROOT))],
                             cwd=kernel.ROOT,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                             encoding="utf8",timeout=1800)
    log = run.stdout
    require(run.returncode == 0, "/lean", log[:1600])
    lines = re.findall(r"^ORPROOF_AXIOMS ([\w.]+) ?(.*)$",log,re.M)
    deps = {name:sorted(filter(None,values.split(","))) for name,values in lines}
    require(len(lines)==len(names) and set(deps)==set(names),"/lean","incomplete audit")
    require(all(set(v) <= {"propext","Quot.sound","Classical.choice"} for v in deps.values()),
            "/lean","forbidden axiom")
    return deps


def certify(instance, reports):
    source,names,scope = generate(instance,reports)
    version = kernel.build(kernel.ROOT)
    deps = check_large(source,names)
    return dict(schema="orproof.shipping-proof.v1", scope=scope, target=kernel.digest(source),
                toolchain=version, axioms=deps, original_integer_model="accepted",
                input_translation="host", algorithm_family="open")


def audit(folder, saved=None):
    before = verify(expect=PIN)
    require(before["status"]=="unchanged","/source","core drift")
    raw = (folder/"cap41.txt").read_bytes()
    reports = []
    for name in ("primary","followup"):
        report = load(folder/f"cap41-{name}.json")
        require(type(report) is dict,"/reports","missing CAP study")
        reports.append(cap41(raw,report,extended=name=="followup"))
    result = certify(parse(raw), reports)
    require(before["current"] == verify(expect=PIN)["current"],"/source","source changed during run")
    if saved is not None:
        compare(saved,result,"/receipt")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder",type=Path)
    parser.add_argument("--replay",type=Path)
    args = parser.parse_args()
    try:
        saved = load(args.replay) if args.replay else None
        require(not args.replay or type(saved) is dict,"/receipt","expected proof receipt")
        print(json.dumps(audit(args.folder,saved),sort_keys=True,separators=(",",":")))
    except (ValueError,OSError,subprocess.TimeoutExpired,RuntimeError) as exc:
        print(json.dumps(dict(status="rejected",reason=str(exc))))
        sys.exit(2)
