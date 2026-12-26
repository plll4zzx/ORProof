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
  let mut q := initial
  let mut states := []
  for chunk in chunks.getElems do
    match feed q (tokenize chunk.getString) with
    | .error msg => throwError "prefix checkpoint: {msg}"
    | .ok state =>
      q := state
      states := state :: states
  return Lean.ShareCommon.shareCommon (toExpr states.reverse)

def stateAt (xs : List Cursor) (i : Nat) := xs[i]?.getD initial
"""


def plan(prefix):
    chunks = blocks.records(prefix,32)
    body = next(packed.modules([],{},1))[2]
    for name in ("SparseStream","SparseBlocks","SparseStages"):
        body += (packed.LIB/(name+".lean")).read_text(encoding="utf8")
    lib = ("library",["ORProof.SparseStream.advance","ORProof.SparseStream.join"],body+PROPOSE,[])
    leaves = []
    for i in range(0,len(chunks),4):
        group = range(i,min(i+4,len(chunks)))
        text = "\n".join(blocks.byte_chunk(j,chunks[j]) for j in group)
        leaves.append(("bytes",[f"scan{j}" for j in group],blocks.OPTIONS+text,[lib[1][-1]]))

    windows = [range(i,min(i+frame.WINDOW,len(chunks))) for i in range(0,len(chunks),frame.WINDOW)]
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
        code = blocks.OPTIONS+f"""theorem step{i} :
    ORProof.SparseStream.Segment {tree(w,'token','List.append')} {previous} {current} :=
  ORProof.SparseStream.one (checkedEq _ _ (by decide +kernel))"""
        edges.append(("stream",[f"step{i}"],code,["scan"]))
        previous = current
    deps = [edge[1][-1] for edge in edges]
    finish = blocks.OPTIONS+f"""open ORProof.SparseStream
theorem prefixFromBytes : lex rawInput = .ok recordsIn ∧ Prefix recordsIn {previous} ∧
    {previous}.phase ≠ ORProof.RawMps.Phase.done :=
  ⟨scan,({blocks.tree(deps,'ORProof.SparseStream.join')}) [] start,by decide +kernel⟩"""
    root = ("prefix",["prefixFromBytes"],finish,deps)
    return [[lib],leaves,[scan],edges,[root]]


def replay(raw,lines,out,jobs=1):
    start = perf_counter()
    if lines<1:
        raise ValueError("positive prefix length required")
    end = -1
    for _ in range(lines):
        end = raw.find(b"\n",end+1)
        if end<0 or end+1==len(raw):
            raise ValueError("expected a proper prefix")
    # Stop before the LF separating this prefix from the next record.
    prefix = raw[:end]
    waves = plan(prefix)
    graph,version,_ = packed.audit(prefix,out,jobs,waves,None)
    result = dict(status="kernel_prefix",scope="mps_byte_prefix",original_model_kernel_proof="open",
                  source=packing.digest(raw),prefix=packing.digest(prefix),bytes=end,lines=lines,
                  windows=len(waves[-2]),modules=graph,toolchain=version,seconds=perf_counter()-start)
    (out/"report.json").write_bytes((json.dumps(result,indent=2)+"\n").encode())
    return result


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("model",type=Path)
    p.add_argument("--lines",type=int,required=True)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--jobs",type=int,default=1)
    a = p.parse_args()
    doc = replay(packing.read(a.model),a.lines,a.out,a.jobs)
    print(json.dumps({k:v for k,v in doc.items() if k!="modules"}))
