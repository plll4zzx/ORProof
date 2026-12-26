"""Compose bounded-size integer certificates with explicit boundary terms."""
import argparse
from collections import Counter
import json
from pathlib import Path

from . import sparse_bytes, packing, packing_proposal
from .sparse import lookup
from formal import kernel


def tree(items, operation):
    if len(items)==1:
        return items[0]
    mid = len(items)//2
    return f"({operation} {tree(items[:mid],operation)} {tree(items[mid:],operation)})"


def records(raw, size):
    lines = raw.split(b"\n")
    return [b"\n".join(lines[start:start+size]) for start in range(0,len(lines),size)]


def normalize(raw,sol,cert):
    columns,x,weights,k,b,z,u,cuts = sparse_bytes.prepare(raw,sol,cert)
    if cuts:
        raise ValueError("use sparse_bytes for derived cuts")
    constraints,cost,_ = matrix(raw)
    return [1]+x,list(zip(weights,constraints,strict=True)),cost,k,b,z,u,columns


def matrix(raw):
    rows,terms,rhs,bounds = packing_proposal.parse(raw)
    if list(rows.values()).count("N")!=1:
        raise ValueError("one objective required")
    constraints = []
    for r,kind in rows.items():
        row = [(0,-rhs.get(r,0))]+[(j+1,a) for j,a in sorted(terms[r].items(),reverse=True)]
        if kind=="N":
            cost = row
        if kind in ("E","L"):
            constraints.append(row)
        if kind in ("E","G"):
            constraints.append([(j,-a) for j,a in row])
    for j,(lo,hi) in enumerate(bounds,1):
        constraints.extend([[(0,lo),(j,-1)],[(0,-hi),(j,1)]])
    return constraints,cost,bounds


def pieces(x,rows,cost,k,size):
    # Assign each price term once, at the first row containing its column.
    # Carries need only the still-unbalanced columns. Zero is the unit column.
    unassigned = dict(cost)
    carry = Counter()
    for start in range(0,len(rows),size):
        group = rows[start:start+size]
        prior = sorted(carry.items())
        price = []
        for w,row in group:
            for j,a in row:
                if j in unassigned:
                    c = unassigned.pop(j)
                    price.append((j,c))
                    carry[j] += k*c
                carry[j] += w*a
        b = carry.pop(0,0)
        carry = Counter({j:a for j,a in carry.items() if a})
        yield group,price,prior,sorted(carry.items()),b,sum(x[j]*a for j,a in price)
    if carry or unassigned:
        raise ValueError("nonzero final boundary")


def point_expr(x):
    """Compress exact repeated schedules, with the unit coordinate separate."""
    for period in range(1,min(65,(len(x)-1)//4+1)):
        if x[1+period:]==x[1:-period]:
            body = lookup(x[1:period+1])
            return f"if i == 0 then {x[0]} else (let i := (i-1) % {period}; {body})"
    return lookup(x)


def generate(raw,sol,cert,size=32,*,normalized=False):
    if size<1:
        raise ValueError("positive block size required")
    x,rows,cost,k,b,z,u,columns = normalize(raw,sol,cert)
    source = [sparse_bytes.library(),(sparse_bytes.LIB/"SparseBlocks.lean").read_text(encoding="utf8"),
              """open ORProof.SparseBlocks ORProof.SparseDual ORProof.SparseBytes
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 32000000""",
              f"def candidate : Point := fun i => {point_expr(x)}"]
    parts = []
    groups = []
    prices = []
    for index,(rs,c,prior,after,a,v) in enumerate(pieces(x,rows,cost,k,size)):
        groups.append(f"r{index}")
        prices.append(f"p{index}")
        parts.append(f"checked{index}")
        source.append(f"""def r{index} : Rows := {rs}
def p{index} : Row := {c}
theorem checked{index} : Piece candidate {k} r{index} p{index} {prior} {after} ({a}) ({v}) :=
  leaf _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)""")
    source.append(f"""def allRows : Rows := {tree(groups,'List.append')}
def allPrices : Row := {tree(prices,'List.append')}
theorem combined : Piece candidate {k} allRows allPrices [] [] ({b}) ({u}) :=
  {tree(parts,'ORProof.SparseBlocks.merge')}
theorem interval : valid true allRows candidate ∧ dot candidate allPrices = ({u} : Int) ∧
    ∀ y, valid true allRows y → ({z} : Int) ≤ dot y allPrices :=
  finish combined (by decide +kernel) ({z}) (by decide +kernel) (by decide +kernel)""")
    names = ["combined","interval"]
    if not normalized:
        lexes = []
        for i,chunk in enumerate(records(raw,size)):
            source.append(f"""def chunk{i} : List Nat := {list(chunk)}
def token{i} := readTokens {json.dumps(chunk.decode("ascii"))}
theorem scan{i} : lex chunk{i} = .ok token{i} := checkedEq _ _ (by decide +kernel)""")
            lexes.append(f"scan{i}")
        text = json.dumps(raw.decode("ascii"))
        joined_bytes = tree([f"chunk{i}" for i in range(len(lexes))],"link")
        joined_tokens = tree([f"token{i}" for i in range(len(lexes))],"List.append")
        source.append(f"""def rawInput : List Nat := {list(raw)}
def expected := readTokens {text}
def layout := readLayout {text}
def decodedModel := readSparse {text}
theorem byteEq : rawInput = {joined_bytes} := by decide +kernel
theorem tokenEq : expected = {joined_tokens} := by decide +kernel
theorem scan : lex rawInput = .ok expected := by
  rw [byteEq,tokenEq]
  exact {tree(lexes,'tokenJoin _ _ _ _')}
theorem mapping : decode rawInput = .ok decodedModel :=
  compose _ _ layout _ scan (checkedEq _ _ (by decide +kernel)) (checkedEq _ _ (by decide +kernel))
theorem orderChecked : decodedModel.names = {json.dumps(columns)} := by decide +kernel
theorem completeRows : allRows.map Prod.snd = decodedModel.rows := by decide +kernel
theorem pricesChecked : ∀ y, dot y allPrices = dot y decodedModel.objective :=
  equalPrice _ _ (by decide +kernel)
theorem fromBytes : ∃ t, decode rawInput = .ok t ∧ Feasible t candidate ∧
    dot candidate t.objective = ({u} : Int) ∧ ∀ y, Feasible t y → ({z} : Int) ≤ dot y t.objective :=
  original combined (by decide +kernel) ({z}) (by decide +kernel) (by decide +kernel)
    rawInput decodedModel mapping completeRows pricesChecked""")
        names += ["byteEq","tokenEq","scan","mapping","orderChecked","completeRows","pricesChecked","fromBytes"]
    source.extend(f"run_cmd ORProof.audit `{n}" for n in names)
    return "\n".join(source)+"\n",names,dict(blocks=len(parts),lower=z,upper=u)


class Parts:
    """Split generated declarations only. Leaf keys include the shared point."""
    def __init__(self,batch):
        if batch<1:
            raise ValueError("positive batch size required")
        self.batch = batch

    def modules(self,source,names,scope):
        import re
        def node(text,stage,decls):
            key = kernel.digest(scope+"\n"+text)
            return dict(key=key,declarations=decls,stage=stage),text

        start = source.index("\ndef r0 : Rows")
        end = source.index("\ndef allRows : Rows")
        header = source[:start]+"\n"
        proofs = re.split(r"(?=\ndef r\d+ : Rows)",source[start:end])[1:]
        if header[:-1]+"".join(proofs)+source[end:]!=source:
            raise ValueError("incomplete module partition")
        base_names = ["ORProof.SparseBlocks.merge","ORProof.SparseBlocks.original",
                      "ORProof.SparseBlocks.tokenJoin"]
        audit = lambda ns: "".join(f"run_cmd ORProof.audit `{n}\n" for n in ns)
        base = node(header+audit(base_names),"library",base_names)
        yield base
        options = ("open ORProof.SparseBlocks ORProof.SparseDual ORProof.SparseBytes\n"
                   "set_option Elab.async false\nset_option maxRecDepth 32000\n"
                   "set_option maxHeartbeats 32000000\n")
        imports = f"import Part{base[0]['key']}\n"
        parents = []
        for offset in range(0,len(proofs),self.batch):
            part = proofs[offset:offset+self.batch]
            decls = [f"checked{i}" for i in range(offset,offset+len(part))]
            module = node(imports+options+"".join(part)+"\n"+audit(decls),"rows",decls)
            parents.append(f"import Part{module[0]['key']}\n")
            yield module
        root = source[end:]
        if "\ndef chunk0 " in root:
            start = root.index("\ndef chunk0 ")
            stop = root.index("\ndef rawInput ")
            chunks = re.split(r"(?=\ndef chunk\d+ : List Nat)",root[start:stop])[1:]
            if "".join(chunks)!=root[start:stop]:
                raise ValueError("incomplete byte partition")
            for offset in range(0,len(chunks),self.batch):
                part = chunks[offset:offset+self.batch]
                decls = [f"scan{i}" for i in range(offset,offset+len(part))]
                module = node(imports+options+"".join(part)+"\n"+audit(decls),"bytes",decls)
                parents.append(f"import Part{module[0]['key']}\n")
                yield module
            root = root[:start]+root[stop:]
        declarations = re.findall(r"^run_cmd ORProof.audit `(\w+)$",root,re.M)
        if not declarations or names[-len(declarations):]!=declarations or not root.endswith("\n"+audit(declarations)):
            raise ValueError("incomplete root audit")
        yield node(imports+"".join(parents)+options+root,"root",declarations)


def check(raw,point,certificate,out,size=32,*,normalized=False,batch=16,session=None,version=None):
    from formal.family_parts import Session
    from tempfile import TemporaryDirectory
    from time import perf_counter
    t = perf_counter()
    code,names,info = generate(raw,point,certificate,size,normalized=normalized)
    out.mkdir(parents=True,exist_ok=False)
    (out/"Replay.lean").write_bytes(code.encode())
    if version is None:
        version = kernel.build(kernel.ROOT)
        result = kernel.lake(kernel.ROOT,"build","ORProof.Mps")
        if result.returncode:
            raise RuntimeError(result.stdout[-500:])
    parts = Parts(batch)
    scope = "normalized_rows" if normalized else "mps_bytes"
    with TemporaryDirectory() as work:
        if session is None:
            session = Session(Path(work),{"rule":"sparse-blocks.v1"})
        expected = [n for d,_ in parts.modules(code,names,"preview") for n in d["declarations"]]
        status,axioms = session.audit(parts,code,expected,scope,version)
        if status!="accepted" or not kernel.valid_audit(expected,axioms):
            raise ValueError("block audit incomplete")
        record = dict(scope=scope,model=packing.digest(raw),point=packing.digest(point),
                      certificate=packing.digest(certificate),program=kernel.digest(code),
                      declarations=expected,toolchain=version,modules=session.graph,
                      reused=session.reused,seconds=perf_counter()-t,**info)
    record["status"] = ("normalized_only" if normalized else
                        "kernel_optimal" if info["lower"]==info["upper"] else "kernel_bounds")
    (out/"report.json").write_bytes((json.dumps(record,indent=2)+"\n").encode())
    return record


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("model",type=Path)
    p.add_argument("point",type=Path)
    p.add_argument("certificate",type=Path)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--rows",type=int,default=32)
    p.add_argument("--batch",type=int,default=16)
    p.add_argument("--normalized-only",action="store_true",help="no claim about the MPS translation")
    a = p.parse_args()
    r = check(packing.read(a.model),packing.read(a.point),a.certificate.read_bytes(),a.out,
              a.rows,batch=a.batch,normalized=a.normalized_only)
    print(json.dumps({k:r[k] for k in ("scope","status","blocks","lower","upper","seconds")}))


if __name__=="__main__":
    main()
