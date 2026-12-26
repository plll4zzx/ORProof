"""Prove both integer bounds on a full signed-unit model with a binary candidate."""
from itertools import groupby
import json
from pathlib import Path
import re
from time import perf_counter

from . import blocks, packed, packing

OPEN = "open ORProof.Frame\n"


def indices(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b


def bits(m):
    if m.bit_length()<128 or m.bit_count()*6>m.bit_length()//4:
        return hex(m)
    return '(indices% "'+','.join(map(str,indices(m)))+'")'


def compact(code):
    return re.sub(r'0x[0-9a-f]+',lambda a:bits(int(a.group(),16)),code)


def witness(s,p,q):
    return (list(indices(p&s)),list(indices(q&s)))


def join(items):
    if len(items)==1:
        return items[0]
    mid = len(items)//2
    a,ha,i = join(items[:mid])
    b,hb,j = join(items[mid:])
    return f"(Tree.fork {i} {a} {b})",f"(meetJoin {i} {ha} {hb})",i+j


def leaf(rows,s):
    vals = [packed.unit(r) for _,r in rows]
    lines = ",".join(f"⟨({v}),{bits(p)},{bits(q)}⟩" for v,p,q in vals)
    hits = [witness(s,p,q) for _,p,q in vals]
    tree = f"(Tree.leaf [{lines}])"
    return tree,f"(meetLeaf _ _ _ {hits} (by decide +kernel))",len(vals)


def pieces(rows,d,s,size):
    """Ordinary constraints are explicit. Only uniform [0,u] runs use boxes."""
    for i in range(0,d["base"],size):
        group = rows[i:min(i+size,d["base"])]
        yield join([leaf(group[j:j+24],s) for j in range(0,len(group),24)])
    def bounds(i):
        j = d["base"]+2*i
        lo,hi = rows[j][1],rows[j+1][1]
        a,b = lo[0][1],-hi[0][1]
        if lo!=[(0,a),(i+1,-1)] or hi!=[(0,-b),(i+1,1)]:
            raise ValueError("unexpected bound order")
        return a,b
    for (lo,hi),group in groupby(range(d["n"]),bounds):
        js = list(group)
        if lo==0 and hi>=1:
            yield f"(Tree.box {js[0]} {len(js)} {hi})",f"(meetBox _ _ {js[0]} {len(js)} {hi} (by decide +kernel))",2*len(js)
        else:
            for i in range(0,len(js),12):
                j = d["base"]+2*js[i]
                yield leaf(rows[j:j+2*min(12,len(js)-i)],s)


def plan(model,batch,size,raw=None):
    if min(batch,size)<1:
        raise ValueError("positive batch sizes required")
    x,rows,_,k,_,_,u,columns,_ = model
    if any(v not in (0,1) for v in x[1:]):
        raise ValueError("binary candidate required")
    s = packed.mask(i for i,v in enumerate(x) if i and v)
    terms,d = packed.projection(model)
    n,off,z = d["n"],d["offset"],d["z"]+d["offset"]
    lib = next(packed.modules(terms,d,batch))[2]
    lib += (packed.LIB/"SparseFrame.lean").read_text(encoding="utf8")+OPEN
    lib += f"def chosen : Nat := {bits(s)}\n"
    base = ["ORProof.Packed.finish","ORProof.Frame.restore","ORProof.Frame.combine"]
    shards,atoms,spans = [],[],[]
    for i,(t,proof,width) in enumerate(pieces(rows,d,s,size)):
        if t.startswith("(Tree.box"):
            atoms.append((t,proof,width))
            spans.append(f"(show span? {t} = some {width} from rfl)")
            continue
        name = f"fits{i}"
        code = OPEN+f"""def fragment{i} : Tree := {t}
theorem extent{i} : span? fragment{i} = some {width} := by decide +kernel
theorem {name} : Meets (binary chosen {n}) {n} fragment{i} := {proof}
"""
        spans.append(f"extent{i}")
        shards.append(("primal",[f"extent{i}",name],code,[base[-1]]))
        atoms.append((f"fragment{i}",name,width))
    tree,proof,width = join(atoms)
    if width!=len(rows):
        raise ValueError("incomplete row coverage")
    index = OPEN+f"""def fullTree : Tree := {tree}
theorem fullIndex : Indexed fullTree {width} := indexed _ _ {blocks.tree(spans,"spanJoin")}
theorem fullPoint : Meets (binary chosen {n}) {n} fullTree := {proof}
"""
    fit = ("body",["fullIndex","fullPoint"],index,[base[-1]]+[ns[-1] for _,ns,_,_ in shards])
    sums = []
    for i,start in enumerate(range(0,len(terms),batch)):
        body,v = packed.leaf(terms[start:start+batch],k,i)
        sums.append(v)
        shards.append(("dual",[f"h{i}"],compact(body),[base[-1]]))
    traces = []
    for start in range(0,len(sums),5):
        decls,body,deps = [],OPEN,["fullPoint"]
        for i in range(start,min(start+5,len(sums))):
            refs = d["refs"][i*batch:(i+1)*batch]
            decls.append(f"sound{i}")
            deps.append(f"h{i}")
            body += f"""theorem sound{i} : Sound fullTree ts{i} :=
  traceOK _ _ {refs} (by decide +kernel)
"""
        traces.append(("sources",decls,body,deps))
    sound = blocks.tree([f"sound{i}" for i in range(len(sums))],"traceJoin")
    fees = [t for t in terms if t[0]=="fee"]
    tariff = compact(",".join(map(packed.literal,fees)))
    hits = [witness(s,p,q) for _,_,p,q in fees]
    end = OPEN+compact(packed.root(sums,d))+f"""def chargesList : List Term := [{tariff}]
theorem fullInterval : Interval fullTree {n} chosen chargesList ({off}) ({z}) ({u}) :=
  ORProof.Frame.combine _ {hits} fullPoint {sound} rfl (by decide +kernel) projectedLower

open ORProof.SparseBytes
theorem originalInterval (m : Model)
    (ok : aligned m fullTree {n} {d['base']} chargesList ({off})) :
    Result m (answer chosen {n}) ({z}) ({u}) := restore fullInterval ok
"""
    names = ["projectedLower","fullInterval","originalInterval"]
    if raw is not None:
        text = json.dumps(raw.decode("ascii"))
        end += f"""noncomputable def original := readSparse {text}
def dataBytes : List Nat := ({text} : String).toList.map Char.toNat
theorem frameFromBytes : ∃ m, decode dataBytes = .ok m ∧ m.names = {json.dumps(columns)} ∧
    Result m (answer chosen {n}) ({z}) ({u}) :=
  ⟨original,checkedEq _ _ (by decide +kernel),by decide +kernel,originalInterval _ (by decide +kernel)⟩
"""
        names.append("frameFromBytes")
    root = ("root",names,end,[ns[-1] for _,ns,_,_ in traces])
    return [[("library",base,lib,[])],shards,[fit],traces,[root]],d


def stream_library(waves):
    stage,names,body,deps = waves[0][0]
    body += (packed.LIB/"SparseStream.lean").read_text(encoding="utf8")
    # The last declaration is the import key of an existing module.
    extra = ["ORProof.SparseStream.advance","ORProof.SparseStream.close",
             "ORProof.SparseStream.decodeStream"]
    waves[0][0] = stage,extra+names,body,deps


WINDOW = 8  # 32 physical lines per independently audited byte fragment
COLUMN_BATCH = 128


def rule_count(chunks):
    """Schedule row blocks only. Lean checks the count against the decoded rules."""
    result = 0
    for chunk in chunks:
        for line in chunk.split(b"\n"):
            fields = line.replace(b"\r",b"").split()
            if fields==[b"COLUMNS"]:
                return result
            if len(fields)==2 and fields[0] in (b"E",b"G",b"L"):
                result += 1
    raise ValueError("missing COLUMNS section")


def stream_mapping(chunks,columns,*,window=WINDOW,width=COLUMN_BATCH):
    """Use the same binary grouping for raw bytes, tokens and parser segments."""
    count = len(columns)
    if min(len(chunks),count,window,width)<1:
        raise ValueError("positive stream dimensions required")
    groups = [range(i,min(i+window,len(chunks))) for i in range(0,len(chunks),window)]
    literals = ",".join(json.dumps(b"\n".join(chunks[i] for i in g).decode("ascii"))
                        for g in groups)
    starts = range(0,count,width)
    names = [json.dumps(columns[i:i+width]) for i in starts]
    rules = rule_count(chunks)
    row_starts = range(0,max(rules,1),width)
    batches = [f"(proposal.batch {i})" for i in range(len(row_starts))]
    last = f"(proposal.atStep {len(groups)-1})"
    matrix = f"(proposal.matrix {len(starts)-1})"

    def group(g,prefix,op):
        return blocks.tree([f"{prefix}{i}" for i in g],op)

    def joined(prefix,op):
        return blocks.tree([group(g,prefix,op) for g in groups],op)

    yield "input",["byteEq","scan"],f"""open ORProof.SparseStream
noncomputable def rawInput : List Nat := {joined('input','link')}
noncomputable def expected := {joined('token','List.append')}
theorem byteEq : rawInput = {joined('chunk','link')} := {joined('boundBytes','linkEq')}
theorem scan : lex rawInput = .ok expected := by
  rw [byteEq]
  exact {joined('scan','tokenJoin _ _ _ _')}
noncomputable def proposal := streamProposal {width} {literals}
noncomputable def streamLayout := assembleLayout {last} proposal.variables
def columnOrder : List String := {blocks.tree(names,'List.append')}
noncomputable def decodedModel := assembleModel streamLayout {matrix} columnOrder
  {blocks.tree(batches,'List.append')}"""
    previous = "ORProof.SparseStream.initial"
    edges = []
    for i,g in enumerate(groups):
        current = f"(proposal.atStep {i})"
        edges.append(f"edge{i}")
        yield "stream",[edges[-1]],f"""theorem edge{i} :
    ORProof.SparseStream.Segment {group(g,'token','List.append')} {previous} {current} :=
  ORProof.SparseStream.one (checkedEq _ _ (by decide +kernel))"""
        previous = current
    previous = "ORProof.SparseStream.emptyMatrix"
    parts,variables,rows = [],[],[]
    for i,start in enumerate(starts):
        current = f"(proposal.matrix {i})"
        length = min(width,count-start)
        variables.append(f"variables{i}")
        parts.append(f"matrix{i}")
        yield "matrix",[variables[-1],parts[-1]],f"""theorem variables{i} :
    ORProof.SparseStream.VarPiece {last} streamLayout {start} {length} {names[i]} := by
  unfold ORProof.SparseStream.VarPiece
  decide +kernel
theorem matrix{i} :
    ORProof.SparseStream.Columns streamLayout {start} {length} {previous} {current} := by
  unfold ORProof.SparseStream.Columns
  decide +kernel"""
        previous = current
    for i,start in enumerate(row_starts):
        rows.append(f"rows{i}")
        yield "rows",[rows[-1]],f"""theorem rows{i} :
    ORProof.SparseStream.RowPiece streamLayout {matrix} {start} {min(width,rules-start)} {batches[i]} := by
  unfold ORProof.SparseStream.RowPiece
  decide +kernel"""
    yield "model",["layoutOK","rowsOK","mapping"],f"""open ORProof.SparseStream
theorem layoutOK : ORProof.SparseStream.finish {last} = .ok streamLayout ∧
    streamLayout.variables.map ORProof.Semantics.Variable.name = columnOrder := by
  have varsOK := {blocks.tree(variables,'varJoin')}
  exact varClose varsOK (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem rowsOK : makeModel streamLayout {matrix} = decodedModel := by
  have printed := {blocks.tree(rows,'rowJoin')}
  exact rowClose printed (by decide +kernel) layoutOK.2
theorem mapping : decode rawInput = .ok decodedModel := by
  have built := {blocks.tree(parts,'ORProof.SparseStream.appendColumns')}
  exact ORProof.SparseStream.decodeStream scan {blocks.tree(edges,'ORProof.SparseStream.join')}
    (ORProof.SparseStream.closeColumns layoutOK.1 built
      (by decide +kernel) (by decide +kernel) rowsOK)"""


def column_checks(i,n,base):
    """Columns advance alongside the row cover, ending at exactly n."""
    end = min(i+COLUMN_BATCH,n)
    prev = f"domain{i}" if i else "rfl"
    prices = f"prices{i}" if i else "rfl"
    before = f"(pricesThrough decodedModel {i})" if i else "[]"
    after = f"(pricesThrough decodedModel {end})" if end<n else "decodedModel.objective.tail"
    return [f"domain{end}",f"prices{end}"],f"""theorem domain{end} :
    domainPrefix decodedModel {base} {n} {end} :=
  moreDomain _ _ _ {i} {end-i} {prev} (by decide +kernel)
theorem prices{end} : ORProof.Packed.priceMatch chargesList {end} {after} :=
  morePrices _ {i} {end-i} {after} {before} {prices} (by decide +kernel)
"""


def staged(waves,raw,d,columns,total,z,u,*,stream=False):
    """Attach the original byte fragments and a checked cover of both row lists."""
    lib,ns,body,deps = waves[0][0]
    for filename in ("SparseBlocks.lean","SparseStages.lean","SparseFrameStages.lean"):
        body += "\n"+(packed.LIB/filename).read_text(encoding="utf8")
    if stream:
        body += (packed.LIB/"SparseWindows.lean").read_text(encoding="utf8")
        body += (packed.LIB/"SparseAssembly.lean").read_text(encoding="utf8")
        ns = ["ORProof.SparseStream.varJoin","ORProof.SparseStream.varClose",
              "ORProof.SparseStream.rowJoin","ORProof.SparseStream.rowClose",
              "ORProof.SparseStream.appendColumns","ORProof.SparseStream.closeColumns",
              "ORProof.Frame.moreDomain","ORProof.Frame.morePrices"]+ns
    waves[0][0] = lib,ns,body,deps
    inputs = []
    chunks = blocks.records(raw,32)
    for i,chunk in enumerate(chunks):
        inputs.append((f"scan{i}",blocks.byte_chunk(i,chunk)))
    byte_deps = []
    for start in range(0,len(inputs),16):
        group = inputs[start:start+16]
        names = [name for name,_ in group]
        chunk = blocks.OPTIONS+"\n".join(src for _,src in group)
        waves[1].append(("bytes",names,chunk,[ns[-1]]))
        byte_deps.append(names[-1])
    predecessor = byte_deps
    steps = []
    mapping = stream_mapping(chunks,columns) if stream else blocks.mapping(raw,columns,32)
    for stage,names,src in mapping:
        steps.append((stage,names,src))
        if stage=="model":
            break
    if len(raw)<=4096:
        steps = [("decode",[name for _,names,_ in steps for name in names],
                  "\n".join(src for _,_,src in steps))]
    edges = []
    for stage,names,src in steps:
        if stage in ("stream","rows","matrix") and stream:
            edges.append((stage,names,blocks.OPTIONS+src,predecessor))
            continue
        if edges:
            waves.append(edges)
            predecessor = [ns[-1] for _,ns,_,_ in edges]
            edges = []
        waves.append([(stage,names,blocks.OPTIONS+src,predecessor)])
        predecessor = [names[-1]]
    n,off = d["n"],d["offset"]
    predecessor.append("originalInterval")
    prev = "rfl"
    for i in range(0,total,COLUMN_BATCH*2):
        end = min(i+COLUMN_BATCH*2,total)
        name = f"lines{end}"
        src = OPEN+f"""theorem {name} : prefixOK {n} fullTree decodedModel {end} :=
  moreLines _ _ _ {i} {end-i} {prev} (by decide +kernel)
"""
        names = []
        if stream and i//2<n:
            names,proof = column_checks(i//2,n,d["base"])
            src += proof
        waves.append([("alignment",names+[name],src,predecessor)])
        prev,predecessor = name,[name]
    domain = f"(closeDomain domain{n})" if stream else "(by decide +kernel)"
    prices = f"prices{n}" if stream else "(by decide +kernel)"
    order = "columnOrder" if stream else json.dumps(columns)
    names_ok = "rfl" if stream else "by decide +kernel"
    final = OPEN+f"""open ORProof.SparseBytes
theorem completeLink : aligned decodedModel fullTree {n} {d['base']} chargesList ({off}) :=
  finishLink (closeLines {prev} (by decide +kernel) (by decide +kernel))
    (by decide +kernel) {domain} (by decide +kernel) {prices}
theorem frameFromBytes : ∃ m, decode rawInput = .ok m ∧ m.names = {order} ∧
    Result m (answer chosen {n}) ({z}) ({u}) :=
  ⟨decodedModel,mapping,{names_ok},originalInterval _ completeLink⟩
"""
    waves.append([("original",["completeLink","frameFromBytes"],final,predecessor)])


def runtime(d,columns):
    order = json.dumps("\n".join(columns))
    return OPEN+(packed.LIB/"SparseStreamIO.lean").read_text(encoding="utf8")+f"""
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected one MPS")
  let m ← parseStream path
  unless String.intercalate "\\n" m.names == {order} do
    throw (IO.userError "column order mismatch")
  unless aligned m fullTree {d['n']} {d['base']} chargesList ({d['offset']}) do
    throw (IO.userError "full model mismatch")
  IO.println "projection_checked"
"""


def replay(raw,point,cert,out,*,batch=96,size=384,jobs=1,mode="runtime"):
    if mode not in ("kernel","staged","stream","runtime","normalized"):
        raise ValueError("unknown linkage")
    start = perf_counter()
    model = blocks.normalize(raw,point,cert)
    waves,d = plan(model,batch,size,raw if mode=="kernel" else None)
    if mode in ("runtime","stream"):
        stream_library(waves)
    if mode in ("staged","stream"):
        staged(waves,raw,d,model[7],len(model[1]),model[5],model[6],stream=mode=="stream")
    link = runtime(d,model[7]) if mode=="runtime" else None
    graph,version,driver = packed.audit(raw,out,jobs,waves,link)
    z,u = model[5:7]
    if z>u:
        raise ValueError("inconsistent interval")
    kernel = mode in ("kernel","staged","stream")
    label = "optimal" if z==u else "bounds"
    doc = dict(status=("kernel_" if kernel else "normalized_")+label,
               original_model_kernel_proof=label if kernel else "open",linkage=mode,
               scope="mps_bytes" if kernel else "full_signed_unit_model",
               model=packing.digest(raw),point=packing.digest(point),certificate=packing.digest(cert),
               columns=d["n"],rows=len(model[1]),cuts=len(model[8]),ones=sum(model[0][1:]),
               scale=d["k"],numerator=model[4],lower=z,upper=u,gap=u-z,
               batch=batch,size=size,jobs=jobs,toolchain=version,modules=graph,driver=driver,
               seconds=perf_counter()-start)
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
    p.add_argument("--rows",type=int,default=384)
    p.add_argument("--jobs",type=int,default=1)
    p.add_argument("--linkage",choices=("runtime","kernel","staged","stream","normalized"),default="runtime")
    a = p.parse_args()
    report = replay(packing.read(a.model),packing.read(a.point),a.certificate.read_bytes(),a.out,
                    batch=a.batch,size=a.rows,jobs=a.jobs,mode=a.linkage)
    print(json.dumps({k:v for k,v in report.items() if k!="modules"}))
