"""Cold prefix proof with byte ranges and parser states attached to each window."""
import argparse
import json
from pathlib import Path
from time import perf_counter

from orproof import blocks, frame, packed, packing
from tests.p7 import record_bytes, stream_prefix

OPTIONS = blocks.OPTIONS + "open ORProof.SparseSpan ORProof.SparseStream\n"
# Long character-list comparisons can exhaust Lean's expression-equality stack.
# Select the encoding before compilation. Both paths prove the same byte equality.
CHAR_LIMIT = 2048
OBSERVATIONS_PER_MODULE = 4


def ranges(prefix, split):
    chunks = stream_prefix.partition(prefix, split)
    offsets = []
    pos = 0
    for chunk in chunks:
        end = pos+len(chunk)
        if prefix[pos:end] != chunk or (end != len(prefix) and prefix[end:end+1] != b"\n"):
            raise ValueError("inconsistent byte partition")
        offsets.append((pos, end))
        pos = end+1
    if pos != len(prefix)+1:
        raise ValueError("incomplete byte partition")
    cuts = [0,len(chunks)]
    if split is not None:
        cuts.insert(1,(split+31)//32)
    windows = [range(i,min(i+frame.WINDOW,b)) for a,b in zip(cuts,cuts[1:])
               for i in range(a,b,frame.WINDOW)]
    return chunks, offsets, windows


def library(*, chars=False):
    body = next(packed.modules([],{},1))[2]
    for name in ("SparseStream","SparseBlocks","SparseStages","SparseAssembly","SparseRecords","SparseSpan"):
        body += (packed.LIB/(name+".lean")).read_text(encoding="utf8")
    names = ["ORProof.SparseRecords.line","ORProof.SparseRecords.scan",
             "ORProof.SparseStream.advance","ORProof.SparseStream.join",
             "ORProof.SparseSpan.leaf","ORProof.SparseSpan.stitch",
             "ORProof.SparseSpan.merge","ORProof.SparseSpan.fromStart"]
    if chars:
        body += (packed.LIB/"SparseChars.lean").read_text(encoding="utf8")
        names = ["ORProof.SparseRecords.bindChars","ORProof.SparseRecords.bindPair",
                 "ORProof.SparseRecords.byteSize"]+names
    return "library",names,body+stream_prefix.PROPOSE+stream_prefix.OBSERVE_BATCH,[]


def char_pair(chunk):
    """Use one original LF near the midpoint, or retain the byte fallback."""
    if not CHAR_LIMIT<len(chunk)<=2*CHAR_LIMIT+1:
        return None
    cuts = [i for i in range(len(chunk)-CHAR_LIMIT-1,CHAR_LIMIT+1) if chunk[i]==10]
    if not cuts:
        return None
    cut = min(cuts,key=lambda i:abs(2*i+1-len(chunk)))
    return chunk[:cut],chunk[cut+1:]


def piece(j, chunk, lo, hi, *, chars=False):
    size = "(by spanRefl)"
    if record_bytes.eligible(chunk):
        literal = json.dumps(chunk.decode("ascii"))
        binding = "by spanRefl"
        rows = f"def rowData{j} : List ORProof.SparseRecords.Record := recordTerms {literal}"
        raw = f"({literal} : String).toList.map Char.toNat"
        if chars and len(chunk)<=CHAR_LIMIT:
            binding = f"ORProof.SparseRecords.bindChars {literal} rowData{j} (by spanRefl)"
        elif chars and (pair:=char_pair(chunk)):
            a,b = (json.dumps(p.decode("ascii")) for p in pair)
            rows = f"""def leftRows{j} : List ORProof.SparseRecords.Record := recordTerms {a}
def rightRows{j} : List ORProof.SparseRecords.Record := recordTerms {b}
def rowData{j} := leftRows{j} ++ rightRows{j}"""
            raw = f"link (({a} : String).toList.map Char.toNat) (({b} : String).toList.map Char.toNat)"
            binding = (f"ORProof.SparseRecords.bindPair {a} {b} leftRows{j} rightRows{j} "
                       "(by decide +kernel) (by decide +kernel) (by spanRefl) (by spanRefl)")
        if chars:
            size = f"(ORProof.SparseRecords.byteSize {lo} {hi} boundBytes{j} (by spanRefl))"
        code = f"""{rows}
def input{j} : List Nat := {raw}
def chunk{j} := ORProof.SparseRecords.bytes rowData{j}
def token{j} := rowData{j}.map ORProof.SparseRecords.words
theorem boundBytes{j} : input{j} = chunk{j} := {binding}
theorem scan{j} : lex chunk{j} = .ok token{j} :=
  ORProof.SparseRecords.scan rowData{j} (by decide +kernel) (by spanRefl)"""
    else:
        code = blocks.byte_chunk(j,chunk)
    return code+f"""
theorem span{j} : Span {lo} {hi} input{j} token{j} :=
  leaf {size} boundBytes{j} scan{j}"""


def tree(w, name, op):
    return blocks.tree([f"{name}{j}" for j in w],op)


def column_ends(chunks, windows):
    """Propose the active column and number of closed columns at each cut."""
    active = None
    closed = 0
    columns = False
    for w in windows:
        for j in w:
            for row in chunks[j].split(b"\n"):
                if row.startswith(b"*"):
                    continue
                fields = row.split()
                if not columns:
                    columns = fields == [b"COLUMNS"]
                elif fields and fields[1:2] != [b"'MARKER'"]:
                    name = fields[0].decode("ascii")
                    if name != active:
                        closed += int(active is not None)
                        active = name
        yield closed,active


def bundle_windows(edges, count):
    """Group adjacent windows without changing statements, order or imports."""
    groups = []
    for i in range(0,len(edges),count):
        batch = edges[i:i+count]
        if any(stage!="window" or parents!=["openEnd"] for stage,_,_,parents in batch):
            raise ValueError("expected independently fused windows")
        names = [name for _,ns,_,_ in batch for name in ns]
        body = "\n".join(code for _,_,code,_ in batch)
        groups.append(("window",names,body,["openEnd"]))
    return groups


def plan(prefix, observation=None, split=None, width=16, *, fuse=False, chars=False, bundle=1):
    if width < 1:
        raise ValueError("positive column batch size required")
    if type(bundle) is not int or bundle<1 or (bundle!=1 and not fuse):
        raise ValueError("window bundling requires a positive count and fused byte proofs")
    chunks, offsets, windows = ranges(prefix,split)
    lib = library(chars=chars)
    shared = [lib[1][-1]]
    literals = ",".join(json.dumps(prefix[offsets[w[0]][0]:offsets[w[-1]][1]].decode("ascii"))
                        for w in windows)
    last = f"(stateAt states {len(windows)-1})"
    proposals = OPTIONS+f"""noncomputable def states := prefixStates {literals}
theorem openEnd : {last}.phase ≠ ORProof.RawMps.Phase.done := by decide +kernel"""
    leaves = [("states",["openEnd"],proposals,shared)]
    edges, index = [], []
    ends = column_ends(chunks,windows)
    previous = "ORProof.SparseStream.initial"
    for i,w in enumerate(windows):
        lo,hi = offsets[w[0]][0],offsets[w[-1]][1]
        deps = ["openEnd"]
        local_names, local_code = [], []
        for start in range(w.start,w.stop,4):
            group = range(start,min(start+4,w.stop))
            body = "\n".join(piece(j,chunks[j],*offsets[j],chars=chars) for j in group)
            names = [f"{kind}{j}" for j in group for kind in ("boundBytes","scan","span")]
            if fuse:
                local_names.extend(names)
                local_code.append(body)
            else:
                leaves.append(("bytes",names,OPTIONS+body,shared))
                deps.append(names[-1])
        current = f"(stateAt states {i})"
        code = f"""theorem step{i} : Run {lo} {hi}
    {tree(w,'input','link')} {tree(w,'token','List.append')} {previous} {current} :=
  ⟨{tree(w,'span','stitch')}, ORProof.SparseStream.one (by spanRefl)⟩"""
        index.append(dict(start=lo,stop=hi,first_chunk=w.start,chunks=len(w),
                          previous=i-1,state=i,sha256=packing.digest(prefix[lo:hi])))
        names = [f"step{i}"]
        if observation is not None:
            count,active = next(ends)
            index[-1].update(closed=count,active=active)
            if active is None:
                claim = f"{current}.cols.matrix = []"
            else:
                obj = json.dumps(observation["objective"])
                claim = f"columnBoundary {current} {obj} {json.dumps(active)} {count} = true"
            code += f"\ntheorem boundary{i} : {claim} := by spanRefl"
            names.append(f"boundary{i}")
        local_code.append(code)
        edges.append(("window" if fuse else "stream",local_names+names,OPTIONS+"\n".join(local_code),deps))
        previous = current

    def join(name,op):
        return blocks.tree([tree(w,name,op) for w in windows],op)

    if bundle>1:
        edges = bundle_windows(edges,bundle)
    deps = [edge[1][-1] for edge in edges]
    body = OPTIONS+f"""noncomputable def rawInput : List Nat := {join('input','link')}
noncomputable def recordsIn := {join('token','List.append')}
theorem covered : Run 0 {len(prefix)} rawInput recordsIn initial {last} :=
  {tree(range(len(windows)),'step','ORProof.SparseSpan.merge')}
theorem exactSize : rawInput.length = {len(prefix)} := (fromStart covered).1
theorem prefixFromBytes : lex rawInput = .ok recordsIn ∧ Prefix recordsIn {last} ∧
    {last}.phase ≠ ORProof.RawMps.Phase.done :=
  ⟨(fromStart covered).2.1,(fromStart covered).2.2,openEnd⟩"""
    names = ["covered","exactSize","prefixFromBytes"]
    if observation is not None:
        helpers,proof = stream_prefix.batch_claims(observation,last,width,shared=True)
        # Share imports only. Each batch has its own goal and axiom audit,
        # and the root still requires every batch in order.
        group = OBSERVATIONS_PER_MODULE if fuse else 1
        for i in range(0,len(helpers),group):
            items = helpers[i:i+group]
            ns = [name for _,names_,_,_ in items for name in names_]
            code = "\n".join(t for _,_,t,_ in items)
            edges.append(("columns",ns,code,["openEnd"]))
            deps.append(ns[-1])
        body += proof
        names.append("columnsFromBytes")
    return [[lib],leaves,edges,[("prefix",names,body,deps)]],index


def prepare(raw,lines,columns):
    if (lines is None) == (columns is None):
        raise ValueError("choose one prefix mode")
    obs = None
    if columns is not None:
        obs = stream_prefix.columns_before_change(raw,columns)
        lines = obs["lines"]
    if type(lines) is not int or lines < 1:
        raise ValueError("expected positive line count")
    pieces = raw.split(b"\n",lines)
    if len(pieces) != lines+1 or not pieces[-1]:
        raise ValueError("expected a proper prefix")
    return b"\n".join(pieces[:-1]),lines,obs


def window_probe(raw,columns,selected,split=None,*,chars=False):
    """Profile local steps only. Omit the prefix root and all global column claims."""
    prefix,_,obs = prepare(raw,None,columns)
    waves,index = plan(prefix,obs,split,fuse=True,chars=chars)
    if (not selected or any(type(i) is not int or not 0 <= i < len(index) for i in selected)
            or selected != sorted(set(selected))):
        raise ValueError("choose distinct increasing window indices inside the prefix")
    local = [waves[2][i] for i in selected]
    # Each checkpoint is a proposal. Only the selected transitions are proved.
    return prefix, waves[:2]+[[node] for node in local], [index[i] for i in selected]


def replay(raw,out,*,lines=None,columns=None,split=None,width=16,jobs=1,fuse=False,chars=False,bundle=1):
    start = perf_counter()
    prefix,lines,obs = prepare(raw,lines,columns)
    waves,index = plan(prefix,obs,split,width,fuse=fuse,chars=chars,bundle=bundle)
    graph,version,_ = packed.audit(prefix,out,jobs,waves,None)
    doc = dict(scope="mps_byte_prefix",status="kernel_columns" if obs else "kernel_prefix",
               original_model_kernel_proof="open",source=packing.digest(raw),prefix=packing.digest(prefix),
               lines=lines,bytes=len(prefix),windows=len(index),ranges=index,modules=graph,
               toolchain=version,jobs=jobs,fused=fuse,seconds=perf_counter()-start)
    if bundle>1:
        doc["windows_per_module"] = bundle
    if chars:
        doc["character_binding"] = True
        doc["character_limit"] = CHAR_LIMIT
        doc["record_extent"] = "bound_field_widths"
    if obs:
        doc.update(columns=columns,observation=obs,width=width)
        doc["observations_per_module"] = OBSERVATIONS_PER_MODULE if fuse else 1
    if split is not None:
        doc["split_after_line"] = split
    (out/"report.json").write_bytes((json.dumps(doc,indent=2)+"\n").encode())
    return doc


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("model",type=Path)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--lines",type=int)
    mode.add_argument("--columns",type=int)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--width",type=int,default=16)
    p.add_argument("--jobs",type=int,default=1)
    p.add_argument("--split",type=int)
    p.add_argument("--fuse",action="store_true",help="compile each window and its byte proofs together")
    p.add_argument("--bundle",type=int,default=1,help="adjacent fused windows per Lean module")
    p.add_argument("--chars",action="store_true",help="prove character equality before byte mapping")
    p.add_argument("--probe-windows",nargs="+",type=int,metavar="INDEX",
                   help="profile selected zero-based fused windows only, without prefix certification")
    a = p.parse_args()
    if a.bundle<1 or (a.bundle!=1 and (not a.fuse or a.probe_windows is not None)):
        p.error("use a positive --bundle with --fuse on a complete prefix")
    if a.probe_windows is not None:
        if a.columns is None or a.jobs != 1 or a.width != 16:
            p.error("window profiling uses --columns, one compiler and the default width")
        from tests.p7 import frame_profile
        raw = packing.read(a.model)
        prefix,waves,index = window_probe(raw,a.columns,a.probe_windows,a.split,chars=a.chars)
        metrics = frame_profile.profile(raw,waves,a.out)
        info = dict(scope="profile_only",source=metrics["model"],prefix=packing.digest(prefix),
                    columns=a.columns,split=a.split,ranges=index,seconds=metrics["seconds"])
        if a.chars:
            info.update(character_binding=True,character_limit=CHAR_LIMIT)
        (a.out/"windows.json").write_bytes((json.dumps(info,indent=2)+"\n").encode())
        print(json.dumps(info))
        raise SystemExit(0)
    doc = replay(packing.read(a.model),a.out,lines=a.lines,columns=a.columns,
                 split=a.split,width=a.width,jobs=a.jobs,fuse=a.fuse,chars=a.chars,bundle=a.bundle)
    print(json.dumps({k:v for k,v in doc.items() if k not in ("modules","ranges","observation")}))
