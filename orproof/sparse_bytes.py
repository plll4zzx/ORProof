"""Kernel replay for a sparse, integral minimization MPS and row multipliers."""
from pathlib import Path
import json

LIB = Path(__file__).resolve().parents[1]/"library/p7"


def library():
    result = (LIB/"RawMps.lean").read_text(encoding="utf8")
    result += (LIB/"SparseDual.lean").read_text(encoding="utf8").split("\n",1)[1]
    return result+(LIB/"SparseBytes.lean").read_text(encoding="utf8")


def generate(raw,point,weights,k,b,z,u,cuts=(),columns=None):
    text = raw.decode("ascii")
    if any(not (32<=ord(c)<=126 or c in "\r\n") for c in text):
        raise ValueError("expected ASCII lines")
    if not weights or any(type(i) is not int for i in [*point,*weights,k,b,z,u]) or min(weights)<0:
        raise ValueError("expected integers and nonnegative multipliers")
    declarations = []
    extras = []
    for i,(ids,support,w) in enumerate(cuts):
        if any(type(v) is not int or v<0 for v in [*support,w,*(v for p in ids for v in p)]):
            raise ValueError("invalid cut")
        row = [(j,-1) for j in support]
        declarations.append(f"""def c{i} : Row := {row}
theorem cut{i} : ∀ x, Feasible inputModel x → dot x ((0,-1)::scale (-1) c{i}) ≤ 0 :=
  derive inputModel {ids} c{i} 2 (-3) (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)""")
        extras.append(f"({w}, (0,-1)::scale (-1) c{i})")
    steps = "\n".join(f"  have h{i} := cut{i} x hx" for i in range(len(cuts)))
    if cuts:
        steps += "\n  simp only [extraRows, holds, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq]\n  exact " + "⟨".join([""]+ [f"h{i}," for i in range(len(cuts))])+"trivial"+"⟩"*len(cuts)
    else:
        steps = "  rfl"
    cut_decls = "\n".join(declarations)
    source = library()+f"""
open ORProof.SparseBytes ORProof.SparseDual
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 32000000
def bytesIn : List Nat := {list(raw)}
def inputModel : Model := readSparse {json.dumps(text)}
def answer : Point := fun i => ({[1]+point} : List Int)[i]?.getD 0
def weightedRows : Rows := ({weights} : List Nat).zip inputModel.rows
def recordTokens := readTokens {json.dumps(text)}
def columnData := readLayout {json.dumps(text)}
theorem lexEq : lex bytesIn = .ok recordTokens := checkedEq _ _ (by decide +kernel)
theorem layoutEq : ORProof.RawMps.assemble recordTokens = .ok columnData :=
  checkedEq _ _ (by decide +kernel)
theorem matrixEq : compile columnData = .ok inputModel := checkedEq _ _ (by decide +kernel)
theorem sourceEq : decode bytesIn = .ok inputModel :=
  compose bytesIn recordTokens columnData inputModel lexEq layoutEq matrixEq
theorem rowEq : weightedRows.map Prod.snd = inputModel.rows := by decide +kernel
theorem pointOK : valid true weightedRows answer := by
  exact ⟨by decide +kernel, fun _ => by decide +kernel, by decide +kernel⟩
{cut_decls}
def extraRows : Rows := [{','.join(extras)}]
theorem justified : ∀ x, Feasible inputModel x → holds x extraRows = true := by
  intro x hx
{steps}
theorem boundOK : cert (weightedRows ++ extraRows) inputModel.objective ({k}) ({b}) = true := by decide +kernel
theorem sparseEnd : ∃ m, decode bytesIn = .ok m ∧ Feasible m answer ∧
    dot answer m.objective = ({u} : Int) ∧ ∀ y, Feasible m y → ({z} : Int) ≤ dot y m.objective :=
  result bytesIn inputModel weightedRows answer ({k}) ({b}) ({z}) ({u}) sourceEq rowEq
    pointOK (by decide +kernel) extraRows justified boundOK (by decide +kernel) (by decide +kernel)
"""
    names = ["lexEq","layoutEq","matrixEq","sourceEq","rowEq","pointOK",*[f"cut{i}" for i in range(len(cuts))],"justified","boundOK","sparseEnd"]
    if columns is not None:
        source += f"theorem namesEq : inputModel.names = {json.dumps(columns)} := by decide +kernel\n"
        names.append("namesEq")
    return source+"".join(f"run_cmd ORProof.audit `{n}\n" for n in names),names


def prepare(raw, sol, certificate):
    """Propose a sparse certificate. The Lean source rederives all facts."""
    from collections import Counter
    from . import packing, packing_proposal
    packing.encode(certificate,raw)
    data = json.loads(certificate)
    k = data["scale"]
    if k<=0:
        raise ValueError("nonpositive scale")
    rows,terms,rhs,bounds = packing_proposal.parse(raw)
    # Preserve first column appearance. Names are checked against decoded bytes.
    order = {}
    stage = ""
    for line in raw.decode("ascii").splitlines():
        if not line.strip() or line.startswith("*"):
            continue
        fields = line.split()
        if not line.startswith(" "):
            stage = fields[0]
        elif stage=="COLUMNS" and fields[1]!="'MARKER'":
            order.setdefault(fields[0],len(order))
    lines = sol.decode("ascii").strip().splitlines()
    tag,claimed = lines[0].split()
    if tag!="=obj=":
        raise ValueError("missing objective")
    x = packing.unique([line.split() for line in lines[1:] if line.strip()])
    if set(x)-order.keys():
        raise ValueError("unknown candidate variable")
    point = [int(x.get(j,"0")) for j in order]
    obj, = [r for r in rows if rows[r]=="N"]
    y = Counter(data["weights"])
    if set(y)-(rows.keys()-{obj}):
        raise ValueError("unknown weighted constraint")
    weights,idx = [],{}
    residual = Counter()
    b = -k*rhs.get(obj,0)
    for r,kind in rows.items():
        for j,a in terms[r].items():
            residual[j] += a*(k if r==obj else -y[r])
        if r==obj:
            continue
        idx[r] = len(weights)
        if kind=="E":
            weights.extend([max(-y[r],0),max(y[r],0)])
        elif kind in ("L","G"):
            weights.append(-y[r] if kind=="L" else y[r])
        else:
            raise ValueError("unsupported constraint")
        b += y[r]*rhs.get(r,0)
    base = len(weights)
    cuts = []
    for sources,w in data["triangles"]:
        if w>=0 or len(set(sources))!=3:
            raise ValueError("invalid triangle")
        counts = Counter()
        ids = []
        for r in sources:
            if rows.get(r) not in ("L","E") or rhs.get(r)!=1 or any(a!=1 for a in terms[r].values()):
                raise ValueError("not a unit packing row")
            counts.update(terms[r])
            ids.append((idx[r],1))
        columns = []
        for j,count in sorted(counts.items()):
            if bounds[j][0]!=0:
                raise ValueError("expected zero lower bound in cut")
            if count%2:
                ids.append((base+2*j,1))
            if count>=2:
                columns.append(j+1)
                residual[j] -= w
        if not columns:
            raise ValueError("empty triangle")
        cuts.append((ids,columns,-w))
        b += w
    for j,(lo,hi) in enumerate(bounds):
        a = residual[j]
        weights.extend([max(a,0),max(-a,0)])
        b += a*(lo if a>=0 else hi)
    return list(order),point,weights,k,b,-(-b//k),int(claimed),cuts


def prove(raw,sol,cert,out):
    from formal import kernel
    from .packing import digest
    columns,*args = prepare(raw,sol,cert)
    source,names = generate(raw,*args,columns=columns)
    out.mkdir(parents=True,exist_ok=False)
    (out/"Replay.lean").write_bytes(source.encode())
    version = kernel.build(kernel.ROOT)
    build = kernel.lake(kernel.ROOT,"build","ORProof.Mps")
    if build.returncode:
        raise RuntimeError(build.stdout[-1000:])
    status,axioms,log = kernel.audited_module(kernel.ROOT,source,names)
    (out/"lean.log").write_bytes(log.encode())
    result = dict(status="open",audit=status,axioms=axioms,toolchain=version,
                  model_sha256=digest(raw),point_sha256=digest(sol),certificate_sha256=digest(cert),
                  module_sha256=digest(source.encode()),profile="sparse_integer_min_mps",
                  trust="file bytes to literal, declared sparse MPS semantics and Lean kernel")
    if status=="accepted":
        lower,upper = args[4:6]
        result.update(status="kernel_optimal" if lower==upper else "kernel_bounds",
                      lower=lower,upper=upper,gap=upper-lower,columns=len(columns),cuts=len(args[-1]))
    (out/"report.json").write_bytes((json.dumps(result,indent=2)+"\n").encode())
    return result


def main(argv=None):
    import argparse
    import subprocess
    from .packing import read
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("model",type=Path)
    p.add_argument("point",type=Path)
    p.add_argument("certificate",type=Path)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--plan",action="store_true",help="inspect certificate size without invoking Lean")
    a = p.parse_args(argv)
    try:
        raw,sol,cert = read(a.model),read(a.point),a.certificate.read_bytes()
        if a.plan:
            columns,_,weights,_,_,_,_,cuts = prepare(raw,sol,cert)
            print(json.dumps(dict(status="unverified_plan",source_bytes=len(raw),
                                  columns=len(columns),inequalities=len(weights),cuts=len(cuts),
                                  cut_sources=sum(len(ids) for ids,_,_ in cuts))))
            return 0
        r = prove(raw,sol,cert,a.out)
    except (ValueError,KeyError,IndexError,OSError,RuntimeError,subprocess.TimeoutExpired) as exc:
        p.error(str(exc))
    print(json.dumps(r,indent=2))
    return int(r["audit"]!="accepted")


if __name__=="__main__":
    raise SystemExit(main())
