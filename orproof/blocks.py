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
    constraints,cost,_ = matrix(raw)
    return [1]+x,list(zip(weights,constraints,strict=True)),cost,k,b,z,u,columns,cuts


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


def pieces(x,rows,cost,k,size,extras=(),*,count_only=False,balanced=False):
    # Assign each price term once, at the first row containing its column.
    # Carries need only the still-unbalanced columns. Zero is the unit column.
    unassigned = dict(cost)
    carry = Counter()
    for group in (seq[i:i+size] for seq in (rows,extras) for i in range(0,len(seq),size)):
        prior = len(carry) if count_only else sorted(carry.items())
        price = []
        for w,row in group:
            for j,a in row:
                if j in unassigned:
                    c = unassigned.pop(j)
                    price.append((j,c))
                    carry[j] += k*c
                carry[j] += w*a
                if not carry[j]:
                    del carry[j]
        b = carry.pop(0,0)
        after = len(carry) if count_only else sorted(carry.items())
        yield group,price,prior,after,b,sum(x[j]*a for j,a in price)
        if balanced:
            carry.clear()
    if carry or unassigned:
        raise ValueError("nonzero final boundary")


def point_expr(x):
    """Compress exact repeated schedules, with the unit coordinate separate."""
    for period in range(1,min(65,(len(x)-1)//4+1)):
        if x[1+period:]==x[1:-period]:
            body = lookup(x[1:period+1])
            return f"if i == 0 then {x[0]} else (let i := (i-1) % {period}; {body})"
    return lookup(x)


# Large files would otherwise be repeated once per checkpoint.
INLINE_BYTES = 128 * 1024
RECORD_BATCH = 400


def byte_chunk(i,chunk):
    text = json.dumps(chunk.decode("ascii"))
    return f"""def chunk{i} : List Nat := {list(chunk)}
noncomputable def input{i} := byteTermOf {text}
noncomputable def token{i} := readTokens {text}
theorem boundBytes{i} : input{i} = chunk{i} := by decide +kernel
theorem scan{i} : lex chunk{i} = .ok token{i} := checkedEq _ _ (by decide +kernel)"""


def mapping(raw,columns,size):
    """Yield ordered checkpoint modules and their complete audit declarations."""
    text = json.dumps(raw.decode("ascii"))
    batches = records(raw,size)
    shared = len(raw)>INLINE_BYTES
    stage_term = "mpsStage" if shared else f"stageData {text}"
    alias = (f'macro "mpsStage " st:str n:num : term => `(stageData {text} $st $n)\n' if shared else "")
    lexes = [f"scan{i}" for i in range(len(batches))]
    def joined(prefix,op):
        return tree([f"{prefix}{i}" for i in range(len(batches))],op)

    yield "input",["byteEq","tokenEq","scan"],f"""noncomputable def rawInput : List Nat := {joined('input','link')}
noncomputable def expected := readTokens {text}
theorem byteEq : rawInput = {joined('chunk','link')} := {joined('boundBytes','linkEq')}
theorem tokenEq : expected = {joined('token','List.append')} := by decide +kernel
theorem scan : lex rawInput = .ok expected := by
  rw [byteEq,tokenEq]
  exact {tree(lexes,'tokenJoin _ _ _ _')}"""

    # Host counts schedule checkpoints only. Lean proves coverage and the last transition.
    counts = Counter()
    section = None
    for line in raw.split(b"\n"):
        if line.startswith(b"*"):
            continue
        counts["sections"] += 1
        fields = line.split()
        if not fields:
            continue
        if len(fields)==1 and fields[0] in (b"ROWS",b"COLUMNS",b"RHS",b"BOUNDS",b"ENDATA"):
            section = fields[0]
        else:
            counts[section] += 1

    def stages(label,key,output,name,call,parser,lines,total,initial=""):
        p = f"(ORProof.RawMps.{parser})"
        body = initial
        eq = "checkedEq _ _ (by decide +kernel)"
        if total>RECORD_BATCH:
            prev = "rfl"
            state = p+".start"
            for i in range(0,total,RECORD_BATCH):
                end = min(total,i+RECORD_BATCH)
                step = f"{key}Step{end}"
                var = f"{key}State{end}"
                yield label,[step],body+f"""noncomputable def {var} := {stage_term} "{key}State" {end}
theorem {step} : checkpoint {p} {lines} {end} = .ok {var} :=
  advance {p} {lines} {i} {end-i} {state} {var} {prev} (checkedEq _ _ (by decide +kernel))"""
                body,prev,state = "",step,var
            eq = f"closeParser {p} {lines} {total} {state} _ {prev} (by decide +kernel) ({eq})"
        yield label,[name],body+f"""noncomputable def {output} := {stage_term} "{key}" 0
theorem {name} : ORProof.RawMps.{call} {lines} = .ok {output} := {eq}"""

    yield from stages("sections","sections","sec","secOK","sections","sectionParser","expected",
                      counts["sections"],alias)
    yield from stages("rules","rules","ruleData","rulesOK","readRules","ruleParser","sec.rows",counts[b"ROWS"])
    count = counts[b"COLUMNS"]
    yield "columns",["prefix0"],"theorem prefix0 : partialCols sec ruleData 0 = .ok col0 := rfl"
    for i in range(0,count,RECORD_BATCH):
        end = min(count,i+RECORD_BATCH)
        yield "columns",[f"prefix{end}"],f"""noncomputable def col{end} := {stage_term} "columns" {end}
theorem prefix{end} : partialCols sec ruleData {end} = .ok col{end} :=
  moreCols sec ruleData {i} {end-i} col{i} col{end} prefix{i} (checkedEq _ _ (by decide +kernel))"""
    yield "columns",["colsOK"],f"""theorem colsOK : ORProof.RawMps.readCols ruleData sec.cols = .ok col{count} :=
  allCols sec ruleData {count} _ prefix{count} (by decide +kernel)"""
    yield from stages("rhs","values","vals","valuesOK","readValues ruleData","valueParser ruleData",
                      "sec.rhs",counts[b"RHS"])
    yield from stages("bounds","limits","limits","limitsOK",f"readLimits col{count}",f"limitParser col{count}",
                      "sec.bounds",counts[b"BOUNDS"])
    yield "layout",["layoutOK"],f"""noncomputable def layout := readLayout {text}
theorem layoutOK : ORProof.RawMps.assemble expected = .ok layout :=
  assembled _ _ _ _ _ _ _ secOK rulesOK colsOK (by decide +kernel) valuesOK limitsOK
    (checkedEq _ _ (by decide +kernel))
theorem matrix0 : partialMatrix layout 0 = coeff0 := rfl"""
    n = len(columns)
    for i in range(0,n,200):
        end = min(n,i+200)
        yield "coefficients",[f"matrix{end}"],f"""noncomputable def coeff{end} := {stage_term} "coefficients" {end}
theorem matrix{end} : partialMatrix layout {end} = coeff{end} :=
  moreMatrix layout {i} {end-i} coeff{i} coeff{end} matrix{i} (by decide +kernel)"""
    yield "model",["mapping"],f"""noncomputable def decodedModel := readSparse {text}
theorem mapping : decode rawInput = .ok decodedModel :=
  compose _ _ _ _ scan layoutOK (compiled layout {n} _ _ matrix{n} (by decide +kernel)
    (by decide +kernel) (by decide +kernel))"""
    yield "rows_match",["orderChecked","completeRows"],f"""theorem orderChecked : decodedModel.names = {json.dumps(columns)} := by decide +kernel
theorem completeRows : baseRows.map Prod.snd = decodedModel.rows := by decide +kernel"""
    yield "prices",["pricesChecked"],"""theorem pricesChecked : ∀ y, dot y allPrices = dot y decodedModel.objective :=
  equalPrice _ _ (by decide +kernel)"""


def cut_proof(i,ids,support,w):
    c = [(j,-1) for j in support]
    return f"""theorem cut{i} : Derived baseRows [({w},(0,-1)::scale (-1) {c})] :=
  single baseRows {ids} {c} {w} (by decide +kernel)"""


def local_cut(raw,point,certificate,out,index):
    """Prove the implication for selected rows, without claiming the source mapping."""
    _,rows,_,_,_,_,_,_,cuts = normalize(raw,point,certificate)
    if not 0<=index<len(cuts):
        raise ValueError("cut index outside certificate")
    ids,support,w = cuts[index]
    selected = [(0,rows[j][1]) for j,_ in ids]
    local = [(j,a) for j,(_,a) in enumerate(ids)]
    code = "\n".join([sparse_bytes.library(),
                      (sparse_bytes.LIB/"SparseBlocks.lean").read_text(encoding="utf8"),
                      "open ORProof.SparseBlocks ORProof.SparseDual",
                      "set_option maxRecDepth 32000","set_option maxHeartbeats 32000000",
                      f"def baseRows : Rows := {selected}",
                      cut_proof(index,local,support,w),f"run_cmd ORProof.audit `cut{index}",""])
    out.mkdir(parents=True,exist_ok=False)
    (out/"Replay.lean").write_bytes(code.encode())
    version = kernel.build(kernel.ROOT)
    build = kernel.lake(kernel.ROOT,"build","ORProof.Mps")
    if build.returncode:
        raise RuntimeError(build.stdout[-500:])
    status,axioms,log = kernel.audited_module(kernel.ROOT,code,[f"cut{index}"])
    (out/"lean.log").write_bytes(log.encode())
    record = dict(status="local_implication" if status=="accepted" else "open",
                  scope="selected_rows_only",original_model_kernel_proof="open",
                  audit=status,axioms=axioms,toolchain=version,program=kernel.digest(code),
                  model=packing.digest(raw),certificate=packing.digest(certificate),
                  point=packing.digest(point),cut=index,source_rows=ids,columns=len(support))
    (out/"report.json").write_bytes((json.dumps(record,indent=2)+"\n").encode())
    return record


def reduction(leaves,original,stage=None):
    """Merge sparse signed residuals with exactly the row tree's bracketing."""
    total = sum(map(len,leaves))
    peak = max(map(len,leaves))
    batch = []
    number = 0

    def flush():
        if batch and stage is not None:
            stage("residuals",[n for n,_ in batch],"\n".join(s for _,s in batch))
        batch.clear()

    def merge(lo,hi):
        nonlocal total,peak,number
        if hi-lo==1:
            return dict(leaves[lo]),f"checked{lo}"
        mid = original if lo<original<hi else (lo+hi)//2
        left,p = merge(lo,mid)
        right,q = merge(mid,hi)
        for j,a in right.items():
            left[j] = left.get(j,0)+a
            if not left[j]:
                del left[j]
        total += len(left)
        peak = max(peak,len(left))
        name = f"residual{number}"
        number += 1
        if stage is not None:
            terms = sorted(left.items())
            batch.append((name,f"def {name} := fuse {terms} {p} {q} (by decide +kernel)"))
            if len(batch)>=32 or len(terms)>=512:
                flush()
        return left,name

    residual,proof = merge(0,len(leaves))
    if residual:
        raise ValueError("nonzero final boundary")
    flush()
    return proof,total,peak


def plan(raw,point,certificate,size):
    """Count live boundary terms without materializing Lean source or carrying snapshots."""
    if size<1:
        raise ValueError("positive block size required")
    x,rows,cost,k,_,_,_,columns,cuts = normalize(raw,point,certificate)
    extras = [(w,[(0,-1)]+[(j,1) for j in support]) for _,support,w in cuts]
    peak = total = blocks = width = 0
    for group,_,_,after,_,_ in pieces(x,rows,cost,k,size,extras,count_only=True):
        blocks += 1
        width = max(width,sum(len(r) for _,r in group))
        peak = max(peak,after)
        total += after
    leaves = [v[3] for v in pieces(x,rows,cost,k,size,extras,balanced=True)]
    _,terms,max_terms = reduction(leaves,(len(rows)+size-1)//size)
    return dict(tree_terms=terms,tree_peak_terms=max_terms,status="unverified_plan",model=packing.digest(raw),source_bytes=len(raw),
                columns=len(columns),rows=len(rows),cuts=len(cuts),blocks=blocks,
                peak_boundary_terms=peak,boundary_terms=total,max_block_terms=width,
                fragments=(raw.count(b"\n")+size)//size)


def generate(raw,sol,cert,size=32,*,normalized=False,balanced=False):
    if size<1:
        raise ValueError("positive block size required")
    x,rows,cost,k,b,z,u,columns,cuts = normalize(raw,sol,cert)
    source = [sparse_bytes.library(),(sparse_bytes.LIB/"SparseBlocks.lean").read_text(encoding="utf8"),
              (sparse_bytes.LIB/"SparseStages.lean").read_text(encoding="utf8"),OPTIONS,
              f"def candidate : Point := fun i => {point_expr(x)}"]
    if balanced:
        source.insert(3,(sparse_bytes.LIB/"SparseResidual.lean").read_text(encoding="utf8"))
    leaves = []
    parts = []
    groups = []
    prices = []
    # Never let a leaf straddle the boundary between original and derived rows.
    extras = [(w,[(0,-1)]+[(j,1) for j in support]) for _,support,w in cuts]
    for index,(rs,c,prior,after,a,v) in enumerate(pieces(x,rows,cost,k,size,extras,balanced=balanced)):
        if balanced:
            leaves.append(after)
        groups.append(f"r{index}")
        prices.append(f"p{index}")
        parts.append(f"checked{index}")
        source.append(f"""def r{index} : Rows := {rs}
def p{index} : Row := {c}
theorem checked{index} : Piece candidate {k} r{index} p{index} {prior} {after} ({a}) ({v}) :=
  leaf _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)""")
    count = (len(rows)+size-1)//size
    def separate(items,op):
        left = tree(items[:count],op)
        if cuts:
            return f"({op} {left} {tree(items[count:],op)})"
        return left

    names = []
    def stage(label,decls,body):
        names.extend(decls)
        source.append("-- stage "+label+" "+" ".join(decls)+"\n"+body)

    source.append(f"def baseRows : Rows := {tree(groups[:count],'List.append')}")
    base = f"def allPrices : Row := {separate(prices,'List.append')}\n"
    if cuts:
        base += f"def derivedRows : Rows := {tree(groups[count:],'List.append')}\n"
        all_rows = "(baseRows ++ derivedRows)"
    else:
        all_rows = "baseRows"
    proof = reduction(leaves,count,stage)[0] if balanced else separate(parts,"ORProof.SparseBlocks.merge")
    stage("combine",["combined"],base+f"""theorem combined : Piece candidate {k} {all_rows} allPrices [] [] ({b}) ({u}) :=
  {proof}""")
    finish = "finish combined"
    if cuts:
        for i,(ids,support,w) in enumerate(cuts):
            stage("cut",[f"cut{i}"],cut_proof(i,ids,support,w))
        proofs = [f"cut{i}" for i in range(len(cuts))]
        joined = [tree(proofs[i:i+size],"ORProof.SparseBlocks.union") for i in range(0,len(cuts),size)]
        stage("derived",["justified"],f"""theorem justified : Derived baseRows derivedRows :=
  {tree(joined,"ORProof.SparseBlocks.union")}""")
        finish = "discharge combined justified"
    stage("interval",["interval"],f"""theorem interval : valid true baseRows candidate ∧ dot candidate allPrices = ({u} : Int) ∧
    ∀ y, valid true baseRows y → ({z} : Int) ≤ dot y allPrices :=
  {finish} (by decide +kernel) ({z}) (by decide +kernel) (by decide +kernel)""")
    if not normalized:
        for i,chunk in enumerate(records(raw,size)):
            source.append(byte_chunk(i,chunk))
        for item in mapping(raw,columns,size):
            stage(*item)
        stage("root",["fromBytes"],f"""theorem fromBytes : ∃ t, decode rawInput = .ok t ∧ Feasible t candidate ∧
    dot candidate t.objective = ({u} : Int) ∧ ∀ y, Feasible t y → ({z} : Int) ≤ dot y t.objective :=
  recover interval rawInput decodedModel mapping completeRows pricesChecked""")
    source.extend(f"run_cmd ORProof.audit `{n}" for n in names)
    return "\n".join(source)+"\n",names,dict(blocks=len(parts),cuts=len(cuts),lower=z,upper=u)


OPTIONS = """open ORProof.SparseBlocks ORProof.SparseDual ORProof.SparseBytes ORProof.SparseStages
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 32000000
noncomputable section
"""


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
        end = source.index("\ndef baseRows : Rows")
        header = source[:start]+"\n"
        proofs = re.split(r"(?=\ndef r\d+ : Rows)",source[start:end])[1:]
        if header[:-1]+"".join(proofs)+source[end:]!=source:
            raise ValueError("incomplete module partition")
        base_names = ["ORProof.SparseBlocks.merge","ORProof.SparseBlocks.original",
                      "ORProof.SparseBlocks.tokenJoin"]
        audit = lambda ns: "".join(f"run_cmd ORProof.audit `{n}\n" for n in ns)
        base = node(header+audit(base_names),"library",base_names)
        yield base
        options = OPTIONS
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
            stop = root.index("\n-- stage input ")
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
        body = root[:-len(audit(declarations))]
        stages = re.split(r"(?=\n-- stage )",body)
        header = stages.pop(0)
        declared = [s.split("\n",2)[1].split()[3:] for s in stages]
        if [d for group in declared for d in group]!=declarations:
            raise ValueError("incorrect stage declarations")
        parents = imports+"".join(parents)
        if len(proofs)<=4 and len(body)<100000:
            yield node(parents+options+root,"root",declarations)
            return
        for i,(s,ds) in enumerate(zip(stages,declared,strict=True)):
            label = s.split("\n",2)[1].split()[2]
            text = parents+options+(header if i==0 else "")+s+"\n"+audit(ds)
            module = node(text,label,ds)
            yield module
            parents = f"import Part{module[0]['key']}\n"


def check(raw,point,certificate,out,size=32,*,normalized=False,batch=16,balanced=False,session=None,version=None):
    from formal.family_parts import Session
    from tempfile import TemporaryDirectory
    from time import perf_counter
    t = perf_counter()
    code,names,info = generate(raw,point,certificate,size,normalized=normalized,balanced=balanced)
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
        record = dict(scope=scope,balanced=balanced,model=packing.digest(raw),point=packing.digest(point),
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
    p.add_argument("--out",type=Path)
    p.add_argument("--rows",type=int,default=32)
    p.add_argument("--batch",type=int,default=16)
    p.add_argument("--tree",action="store_true",help="sum independent residuals in a balanced tree")
    scope = p.add_mutually_exclusive_group()
    scope.add_argument("--plan",action="store_true",help="only count sparse blocks and live terms")
    scope.add_argument("--local-cut",type=int,help="check one implication on selected rows only")
    scope.add_argument("--normalized-only",action="store_true",help="no claim about the MPS translation")
    a = p.parse_args()
    if not a.plan and not a.out:
        p.error("--out is required for replay")
    data = packing.read(a.model),packing.read(a.point),a.certificate.read_bytes()
    if a.plan:
        print(json.dumps(plan(*data,a.rows)))
        return
    if a.local_cut is not None:
        result = local_cut(*data,a.out,a.local_cut)
        print(json.dumps(result))
        raise SystemExit(int(result["audit"]!="accepted"))
    r = check(*data,a.out,
              a.rows,batch=a.batch,normalized=a.normalized_only,balanced=a.tree)
    print(json.dumps({k:r[k] for k in ("scope","status","blocks","lower","upper","seconds")}))


if __name__=="__main__":
    main()
