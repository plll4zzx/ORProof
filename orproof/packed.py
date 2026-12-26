"""Exact dual projection for nonnegative integer models with signed unit rows."""
from pathlib import Path
import json

from . import blocks, packing, sparse_bytes
from formal import kernel

LIB = Path(__file__).resolve().parents[1]/"library/p7"


def mask(js):
    m = 0
    for j in js:
        bit = 1 << (j-1)
        if m & bit:
            raise ValueError("duplicate column")
        m |= bit
    return m


def unit(row):
    const = 0
    p = q = 0
    for j,a in row:
        if j==0:
            const += a
        elif a:
            bit = 1 << (j-1)
            if abs(a)!=1 or ((p|q)&bit):
                raise ValueError("expected distinct signed unit coefficients")
            if a>0:
                p |= bit
            else:
                q |= bit
    return const,p,q


def project(raw,point,cert):
    return projection(blocks.normalize(raw,point,cert))


def projection(model):
    _,rows,cost,k,b,z,_,columns,cuts = model
    n = len(columns)
    start = len(rows)-2*n
    if any(rows[start+2*i][1][0][1]<0 for i in range(n)):
        raise ValueError("negative variable lower bound")
    terms = []
    refs = []
    for i,(w,row) in enumerate(rows):
        if w<0:
            raise ValueError("negative weight")
        # Zero lower bounds follow from nonnegativity. Their multipliers
        # reappear in the final componentwise slack proof.
        if w and not (i>=start and (i-start)%2==0 and row[0][1]==0):
            terms.append(("row",w,*unit(row)))
            refs.append([i])
    for ids,support,w in cuts:
        triple = []
        for i,mult in ids[:3]:
            a,p,q = unit(rows[i][1])
            if a!=-1 or q or mult!=1 or i>=start:
                raise ValueError("packing source")
            triple.append(p)
        terms.append(("cut",w,*triple,mask(support)))
        refs.append([i for i,_ in ids[:3]])
    offset = sum(a for j,a in cost if not j)
    for bit in range(max(abs(a) for _,a in cost).bit_length()):
        w = 1 << bit
        p = mask(j for j,a in cost if j and a>0 and a&w)
        q = mask(j for j,a in cost if j and a<0 and (-a)&w)
        if p or q:
            terms.append(("fee",w,p,q))
            refs.append([])
    if not terms:
        terms.append(("fee",1,0,0))
        refs.append([])
    if k<1 or any(t[1]*(k if t[0]=="fee" else 1)>=2**64 for t in terms):
        raise ValueError("multiplier outside 64-bit profile")
    return terms,dict(n=n,base=start,k=k,b=b-k*offset,z=z-offset,offset=offset,refs=refs)


def add(a,b):
    out = []
    c = 0
    for i in range(max(len(a),len(b))):
        p,q = a[i] if i<len(a) else 0,b[i] if i<len(b) else 0
        out.append(p^q^c)
        c = (p&q)|((p^q)&c)
    if c:
        out.append(c)
    return out


def multiply(w,m):
    return [m if w&(1<<i) else 0 for i in range(w.bit_length())]


def combine(a,b):
    return (add(a[0],b[0]),add(a[1],b[1]),a[2]+b[2])


def aggregate(terms,k):
    s = ([],[],0)
    for t in terms:
        kind,w,*args = t
        if kind=="fee":
            w *= k
            r,p,q = 0,*args
        elif kind=="row":
            r,p,q = args
        else:
            r,p,q = -1,args[-1],0
        s = combine(s,(multiply(w,p),multiply(w,q),r*w))
    return s


def show(xs):
    return "["+",".join(hex(x) for x in xs)+"]"


def summary(s):
    return f"⟨{show(s[0])},{show(s[1])},({s[2]})⟩"


def literal(t):
    kind,w,*args = t
    rhs = f" ({args.pop(0)})" if kind=="row" else ""
    return f".{kind} {w}{rhs} "+" ".join(hex(m) for m in args)


def leaf(terms,k,i):
    s = aggregate(terms,k)
    body = ",\n".join(map(literal,terms))
    return f"""def ts{i} : List Term := [{body}]
noncomputable def s{i} : ORProof.Packed.Sum := {summary(s)}
theorem h{i} : Bound {k} ts{i} s{i} :=
  batch _ _ _ (by decide +kernel) (by decide +kernel)
""",s


OPTIONS = """open ORProof.Packed
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000
"""


def slack(p,q):
    out = []
    borrow = 0
    for i in range(max(len(p),len(q))):
        a = p[i] if i<len(p) else 0
        b = q[i] if i<len(q) else 0
        out.append(a^b^borrow)
        borrow = (~a & (b|borrow)) | (b&borrow)
    if borrow:
        raise ValueError("negative objective residual")
    return out


def root(sums,d):
    k,n,z,off = (d[key] for key in ("k","n","z","offset"))
    p,q,r = ([],[],0)
    for s in sums:
        p,q,r = combine((p,q,r),s)
    if r!=d["b"]:
        raise ValueError("constant mismatch")
    names = [f"ts{i}" for i in range(len(sums))]
    items = blocks.tree(names,"List.append")
    def proof(i,j):
        if j-i==1:
            return f"h{i}"
        mid = (i+j)//2
        return f"(ORProof.Packed.merge (join _ _) {proof(i,mid)} {proof(mid,j)} rfl)"
    return f"""def selected : List Term := {items}
theorem projectedLower : ∀ x, (∀ i, 0 ≤ x i) → Sat x {n} selected →
    ({z+off} : Int) ≤ cost x {n} selected + ({off}) := by
  intro x hx ht
  have h : ({z} : Int) ≤ cost x {n} selected :=
    finish {proof(0,len(sums))} {show(slack(p,q))} ({z})
      (by decide +kernel) (by decide +kernel) (by decide +kernel) x {n} hx ht
  omega
"""


def bridge(d,raw=None):
    n,base,off = (d[key] for key in ("n","base","offset"))
    args = f"{n} {base} selected references ({off})"
    z = d["z"]+off
    code = f"""open ORProof.SparseBytes
def references : List (List Nat) := {d["refs"]}
theorem modelLower (m : Model) (ok : linked m {args}) :
    ∀ y, Feasible m y → ({z} : Int) ≤ ORProof.SparseDual.dot y m.objective :=
  transfer m {args} ({z}) ok projectedLower
"""
    if raw is None:
        return ["modelLower"],code
    text = json.dumps(raw.decode("ascii"))
    return ["modelLower","packedFromBytes"], code+f"""noncomputable def original := readSparse {text}
def dataBytes : List Nat := ({text} : String).toList.map Char.toNat
theorem packedFromBytes :
    ∃ m, decode dataBytes = .ok m ∧
    ∀ y, Feasible m y → ({z} : Int) ≤ ORProof.SparseDual.dot y m.objective :=
  ⟨original,checkedEq _ _ (by decide +kernel),modelLower _ (by decide +kernel)⟩
"""


def parser():
    return """open ORProof.RawMps ORProof.SparseBytes

-- Execute the same predicates on large files without claiming kernel reduction.
def parseFile (raw : String) : Except String Model := do
  unless raw.toUTF8.data.all (fun b => b == 10 || b == 13 || (32 ≤ b && b ≤ 126)) do
    throw "expected ASCII MPS"
  let lines := (raw.splitOn "\\n").flatMap tokenize
  ORProof.SparseBytes.compile (← assemble lines)

"""


def runtime(d):
    return parser()+"""def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected one MPS")
  let m ← IO.ofExcept (parseFile (← IO.FS.readFile path))
""" + f"""  unless linked m {d['n']} {d['base']} selected references ({d['offset']}) do
    throw (IO.userError "projection does not match original model")
  IO.println "projection_checked"
"""


def modules(terms,d,batch,raw=None):
    if batch<1:
        raise ValueError("positive batch required")
    sums = []
    lib = (sparse_bytes.library()+
           (LIB/"SparsePacked.lean").read_text(encoding="utf8").split("\n",1)[1]+
           (LIB/"SparseBridge.lean").read_text(encoding="utf8"))
    yield "base",["ORProof.Packed.justified","ORProof.Packed.finish","ORProof.Packed.transfer"],lib
    for i,start in enumerate(range(0,len(terms),batch)):
        code,s = leaf(terms[start:start+batch],d["k"],i)
        sums.append(s)
        yield "rows",[f"h{i}"],code
    names,link = bridge(d,raw)
    yield "root",["projectedLower",*names],root(sums,d)+link


def audit(raw,out,jobs,waves,link):
    """Compile cold. Each wave may import only declared, audited predecessors."""
    from concurrent.futures import ThreadPoolExecutor
    from functools import partial
    from tempfile import TemporaryDirectory
    from time import perf_counter
    from formal.family_parts import Session
    if not 1<=jobs<=4:
        raise ValueError("use one to four concurrent compilers")
    if kernel.transport.get() is not None:
        raise RuntimeError("local Lean session required")
    names = [n for wave in waves for (_,ns,_,_) in wave for n in ns]
    if not kernel.valid_declarations(names) or not waves[-1] or len(waves[-1])!=1:
        raise ValueError("invalid module plan")
    out.mkdir(parents=True,exist_ok=False)
    version = kernel.build(kernel.ROOT)
    build = kernel.lake(kernel.ROOT,"build","ORProof.Mps")
    if build.returncode:
        raise RuntimeError(build.stdout[-500:])
    graph = []
    driver = None
    with TemporaryDirectory() as work:
        session = Session(Path(work),{})
        checked = {}
        def check(item):
            stage,decls,body,deps = item
            parents = [checked[name] for name in deps]
            header = "".join(f"import Part{p['key']}\n" for p in parents)
            code = header+(OPTIONS if parents else "")+body+"\n"
            code += "".join(f"run_cmd ORProof.audit `{n}\n" for n in decls)
            key = kernel.digest(code)
            label = decls[-1].split(".")[-1]
            (out/f"Part{key}.lean").write_bytes(code.encode())
            t = perf_counter()
            status,axioms,log = kernel.audited_module(kernel.ROOT,code,decls,backend=partial(session._compile,key))
            (out/(label+".log")).write_bytes(log.encode())
            if status!="accepted" or not kernel.valid_audit(decls,axioms):
                raise ValueError(f"proof failed at {label}: {status}")
            return dict(stage=stage,key=key,declarations=decls,axioms=axioms,
                        seconds=perf_counter()-t,seal=session._seal(key,axioms))
        with ThreadPoolExecutor(jobs) as pool:
            for wave in waves:
                nodes = list(pool.map(check,wave))
                graph.extend(nodes)
                checked.update((m["declarations"][-1],m) for m in nodes)
        if link is not None:
            source = "import Part"+graph[-1]["key"]+"\n"+OPTIONS+link
            path = Path(work)/"Link.lean"
            path.write_bytes(source.encode())
            (out/path.name).write_bytes(source.encode())
            driver = kernel.digest(source)
            model = Path(work)/"raw.mps"
            model.write_bytes(raw)
            # This is a diagnostic interpreter run, outside the kernel audit.
            # Keep the proof compiler's timeout unchanged.
            import os
            import subprocess
            env = dict(os.environ,LEAN_PATH=str(work))
            binary = "lake"
            if os.name=="nt" and kernel.PORTABLE.is_dir():
                env["PATH"] = str(kernel.PORTABLE)+os.pathsep+env["PATH"]
                binary = str(kernel.PORTABLE/"lake.exe")
            result = subprocess.run([binary,"env","lean","-s65536","--run",str(path),str(model)],
                                    cwd=kernel.ROOT,env=env,stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT,encoding="utf8",timeout=900)
            (out/"link.log").write_bytes(result.stdout.encode())
            if result.returncode or result.stdout.strip()!="projection_checked":
                raise ValueError("model linkage failed: "+result.stdout[-500:])
        for node in graph:
            if session._seal(node["key"],node["axioms"])!=node["seal"]:
                raise ValueError("compiled module changed")
    if [n for node in graph for n in node["declarations"]]!=names:
        raise ValueError("incomplete audit")
    return graph,version,driver


def replay(raw,point,cert,out,batch=96,jobs=1,*,from_bytes=False):
    from time import perf_counter
    start = perf_counter()
    terms,d = project(raw,point,cert)
    parts = list(modules(terms,d,batch,raw if from_bytes else None))
    deps = [ns[-1] for _,ns,_ in parts[:-1]]
    waves = [[(*parts[0],[])],[(*item,deps[:1]) for item in parts[1:-1]],[(*parts[-1],deps)]]
    graph,version,driver = audit(raw,out,jobs,waves,None if from_bytes else runtime(d))
    doc = dict(status="kernel_lower" if from_bytes else "projected_lower",
               original_model_kernel_proof="lower_only" if from_bytes else "open",
               linkage="kernel" if from_bytes else "runtime",driver=driver,
               scope="signed_unit_lower_only",primal="unchecked",model=packing.digest(raw),point=packing.digest(point),
               certificate=packing.digest(cert),lower=d["z"]+d["offset"],columns=d["n"],
               terms=len(terms),cuts=sum(t[0]=="cut" for t in terms),rows=sum(t[0]=="row" for t in terms),
               scale=d["k"],numerator=d["b"]+d["k"]*d["offset"],offset=d["offset"],source_rows=d["refs"],batch=batch,
               toolchain=version,modules=graph,jobs=jobs,seconds=perf_counter()-start)
    (out/"report.json").write_bytes((json.dumps(doc,indent=2)+"\n").encode())
    return doc


if __name__=="__main__":
    import argparse
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("model",type=Path)
    p.add_argument("point",type=Path)
    p.add_argument("certificate",type=Path)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--batch",type=int,default=96)
    p.add_argument("--jobs",type=int,default=1)
    p.add_argument("--from-bytes",action="store_true",help="reduce decoder and links in kernel for small inputs")
    a = p.parse_args()
    report = replay(packing.read(a.model),packing.read(a.point),a.certificate.read_bytes(),a.out,a.batch,a.jobs,from_bytes=a.from_bytes)
    print(json.dumps({k:v for k,v in report.items() if k not in ("modules","source_rows")}))
