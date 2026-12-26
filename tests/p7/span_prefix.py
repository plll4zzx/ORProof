"""Cold prefix proof with byte ranges and parser states attached to each window."""
import argparse
import json
from pathlib import Path
from time import perf_counter

from orproof import blocks, frame, packed, packing
from tests.p7 import record_bytes, stream_prefix

OPTIONS = blocks.OPTIONS + "open ORProof.SparseSpan ORProof.SparseStream\n"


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


def library():
    body = next(packed.modules([],{},1))[2]
    for name in ("SparseStream","SparseBlocks","SparseStages","SparseAssembly","SparseRecords","SparseSpan"):
        body += (packed.LIB/(name+".lean")).read_text(encoding="utf8")
    names = ["ORProof.SparseRecords.line","ORProof.SparseRecords.scan",
             "ORProof.SparseStream.advance","ORProof.SparseStream.join",
             "ORProof.SparseSpan.leaf","ORProof.SparseSpan.stitch",
             "ORProof.SparseSpan.merge","ORProof.SparseSpan.fromStart"]
    return "library",names,body+stream_prefix.PROPOSE+stream_prefix.OBSERVE_BATCH,[]


def piece(j, chunk, lo, hi):
    if record_bytes.eligible(chunk):
        code = record_bytes.declaration(j, chunk)
        # Match the entire generated line, never text inside an input literal.
        eq = f"\ntheorem boundBytes{j} : input{j} = chunk{j} := by "
        if code.count(eq+"decide +kernel\n") != 1:
            raise ValueError("unexpected byte theorem")
        code = code.replace(eq+"decide +kernel\n",eq+"spanRefl\n")
    else:
        code = blocks.byte_chunk(j,chunk)
    return code+f"""
theorem span{j} : Span {lo} {hi} input{j} token{j} :=
  leaf (by spanRefl) boundBytes{j} scan{j}"""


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


def plan(prefix, observation=None, split=None, width=16):
    if width < 1:
        raise ValueError("positive column batch size required")
    chunks, offsets, windows = ranges(prefix,split)
    lib = library()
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
        for start in range(w.start,w.stop,4):
            group = range(start,min(start+4,w.stop))
            body = OPTIONS+"\n".join(piece(j,chunks[j],*offsets[j]) for j in group)
            names = [f"{kind}{j}" for j in group for kind in ("boundBytes","scan","span")]
            leaves.append(("bytes",names,body,shared))
            deps.append(names[-1])
        current = f"(stateAt states {i})"
        code = OPTIONS+f"""theorem step{i} : Run {lo} {hi}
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
        edges.append(("stream",names,code,deps))
        previous = current

    def join(name,op):
        return blocks.tree([tree(w,name,op) for w in windows],op)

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
        helpers,proof = stream_prefix.batch_claims(observation,last,width)
        for stage,ns,code,_ in helpers:
            edges.append((stage,ns,code,["openEnd"]))
            deps.append(ns[-1])
        body += proof
        names.append("columnsFromBytes")
    return [[lib],leaves,edges,[("prefix",names,body,deps)]],index


def replay(raw,out,*,lines=None,columns=None,split=None,width=16,jobs=1):
    start = perf_counter()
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
    prefix = b"\n".join(pieces[:-1])
    waves,index = plan(prefix,obs,split,width)
    graph,version,_ = packed.audit(prefix,out,jobs,waves,None)
    doc = dict(scope="mps_byte_prefix",status="kernel_columns" if obs else "kernel_prefix",
               original_model_kernel_proof="open",source=packing.digest(raw),prefix=packing.digest(prefix),
               lines=lines,bytes=len(prefix),windows=len(index),ranges=index,modules=graph,
               toolchain=version,jobs=jobs,seconds=perf_counter()-start)
    if obs:
        doc.update(columns=columns,observation=obs,width=width)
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
    a = p.parse_args()
    doc = replay(packing.read(a.model),a.out,lines=a.lines,columns=a.columns,
                 split=a.split,width=a.width,jobs=a.jobs)
    print(json.dumps({k:v for k,v in doc.items() if k not in ("modules","ranges","observation")}))
