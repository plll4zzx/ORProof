"""Audit an LF-delimited prefix without closing the parser or asserting a model."""
import argparse
import json
from pathlib import Path
from time import perf_counter

from orproof import blocks, frame, packed, packing


PROPOSE = """
open ORProof.SparseStream ORProof.RawMps
open Lean in
elab "prefixStates " chunks:str,+ : term => do
  return (← stateTerms (chunks.getElems.map fun s => s.getString)).2

def stateAt (xs : List Cursor) (i : Nat) := xs[i]?.getD initial
"""


OBSERVE = """
def firstColumn (q : Cursor) (obj first nextName : String)
    (entries : List (String × Int)) : Bool :=
  q.phase == Phase.cols && q.rules.obj == obj && obj != "" &&
  q.cols.integers.has first && first != nextName && !entries.isEmpty &&
  entries.all (fun p => q.rules.names.has p.1) &&
  match q.cols.matrix with
  | [(y,_),(x,es)] => y == nextName && x == first && es.reverse == entries
  | _ => false
"""


def first_column(raw):
    """Propose only the first complete integer column. Lean checks the entire prefix."""
    stage = obj = first = None
    entries = []
    for i, line in enumerate(raw.split(b"\n"), 1):
        if not line.strip() or line.startswith(b"*"):
            continue
        parts = line.decode("ascii").split()
        if not line.startswith(b" "):
            stage = parts[0]
        elif stage == "ROWS" and parts[0] == "N":
            obj = parts[1]
        elif stage == "COLUMNS" and parts[1] != "'MARKER'":
            name, *fields = parts
            if first is None:
                first = name
            if name != first:
                if not obj or not entries:
                    raise ValueError("missing first column or objective")
                return dict(lines=i, objective=obj, first=first, next=name, entries=entries)
            if len(fields) not in (2, 4):
                raise ValueError("expected one or two coefficients")
            entries.extend((r, int(v)) for r, v in zip(fields[::2], fields[1::2]))
    raise ValueError("no change of column")


def plan(prefix, observation=None, split=None):
    if split is None:
        chunks = blocks.records(prefix,32)
    else:
        lines = prefix.split(b"\n")
        if not 0 < split < len(lines):
            raise ValueError("split outside prefix")
        chunks = blocks.records(b"\n".join(lines[:split]),32)+blocks.records(b"\n".join(lines[split:]),32)
    body = next(packed.modules([],{},1))[2]
    for name in ("SparseStream","SparseBlocks","SparseStages","SparseAssembly"):
        body += (packed.LIB/(name+".lean")).read_text(encoding="utf8")
    lib = ("library",["ORProof.SparseStream.advance","ORProof.SparseStream.join"],
           body+PROPOSE+(OBSERVE if observation else ""),[])
    leaves = []
    for i in range(0,len(chunks),4):
        group = range(i,min(i+4,len(chunks)))
        text = "\n".join(blocks.byte_chunk(j,chunks[j]) for j in group)
        leaves.append(("bytes",[f"scan{j}" for j in group],blocks.OPTIONS+text,[lib[1][-1]]))

    breaks = [0, len(chunks)]
    if split is not None:
        breaks.insert(1,(split+31)//32)
    windows = [range(i,min(i+frame.WINDOW,b)) for a,b in zip(breaks,breaks[1:])
               for i in range(a,b,frame.WINDOW)]
    literals = ",".join(json.dumps(b"\n".join(chunks[j] for j in w).decode("ascii")) for w in windows)

    def tree(w,prefix,op):
        return blocks.tree([f"{prefix}{i}" for i in w],op)

    def join(prefix,op):
        return blocks.tree([tree(w,prefix,op) for w in windows],op)

    start = blocks.OPTIONS+f"""noncomputable def rawInput : List Nat := {join('input','link')}
noncomputable def recordsIn := {join('token','List.append')}
noncomputable def states := prefixStates {literals}
theorem byteEq : rawInput = {join('chunk','link')} := {join('boundBytes','linkEq')}
theorem scan : lex rawInput = .ok recordsIn := by
  rw [byteEq]
  exact {join('scan','tokenJoin _ _ _ _')}"""
    scan = ("input",["byteEq","scan"],start,[leaf[1][-1] for leaf in leaves])
    edges = []
    previous = "ORProof.SparseStream.initial"
    for i,w in enumerate(windows):
        current = f"(stateAt states {i})"
        # Definitional equality lets the kernel share the unchanged tail of
        # the cursor instead of running DecidableEq over its entire history.
        code = blocks.OPTIONS+f"""theorem step{i} :
    ORProof.SparseStream.Segment {tree(w,'token','List.append')} {previous} {current} :=
  ORProof.SparseStream.one rfl"""
        edges.append(("stream",[f"step{i}"],code,["scan"]))
        previous = current
    deps = [edge[1][-1] for edge in edges]
    finish = blocks.OPTIONS+f"""open ORProof.SparseStream
theorem prefixFromBytes : lex rawInput = .ok recordsIn ∧ Prefix recordsIn {previous} ∧
    {previous}.phase ≠ ORProof.RawMps.Phase.done :=
  ⟨scan,({blocks.tree(deps,'ORProof.SparseStream.join')}) [] start,by decide +kernel⟩"""
    names = ["prefixFromBytes"]
    if observation:
        args = " ".join(json.dumps(observation[key]) for key in ("objective","first","next"))
        terms = ",".join(f"({json.dumps(r)},({v}))" for r,v in observation["entries"])
        finish += f"""
theorem firstColumnFromBytes : ∃ ts q, lex rawInput = .ok ts ∧ Prefix ts q ∧
    firstColumn q {args} [{terms}] = true :=
  ⟨recordsIn,{previous},prefixFromBytes.1,prefixFromBytes.2.1,by decide +kernel⟩"""
        names.append("firstColumnFromBytes")
    root = ("prefix",names,finish,deps)
    return [[lib],leaves,[scan],edges,[root]]


def replay(raw,lines,out,jobs=1,*,column=False,split=None):
    start = perf_counter()
    observation = first_column(raw) if column else None
    if observation:
        lines = observation["lines"]
    if lines is None or lines<1:
        raise ValueError("positive prefix length required")
    end = -1
    for _ in range(lines):
        end = raw.find(b"\n",end+1)
        if end<0 or end+1==len(raw):
            raise ValueError("expected a proper prefix")
    # Stop before the LF separating this prefix from the next record.
    prefix = raw[:end]
    waves = plan(prefix,observation,split)
    graph,version,_ = packed.audit(prefix,out,jobs,waves,None)
    result = dict(status="kernel_prefix",scope="mps_byte_prefix",original_model_kernel_proof="open",
                  source=packing.digest(raw),prefix=packing.digest(prefix),bytes=end,lines=lines,
                  windows=len(waves[-2]),modules=graph,toolchain=version,seconds=perf_counter()-start)
    if observation:
        result.update(status="kernel_first_column",observation=observation)
    if split is not None:
        result["split_after_line"] = split
    (out/"report.json").write_bytes((json.dumps(result,indent=2)+"\n").encode())
    return result


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("model",type=Path)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--lines",type=int)
    mode.add_argument("--first-column",action="store_true")
    p.add_argument("--split",type=int)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--jobs",type=int,default=1)
    a = p.parse_args()
    doc = replay(packing.read(a.model),a.lines,a.out,a.jobs,column=a.first_column,split=a.split)
    print(json.dumps({k:v for k,v in doc.items() if k!="modules"}))
