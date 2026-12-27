"""Audit an LF-delimited prefix without closing the parser or asserting a model."""
import argparse
import json
from pathlib import Path
from time import perf_counter

from orproof import blocks, frame, packed, packing
from tests.p7 import record_bytes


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


OBSERVE_BATCH = """
def columnBoundary (q : Cursor) (obj nextName : String) (count : Nat) : Bool :=
  q.phase == Phase.cols && q.rules.obj == obj && obj != "" &&
  q.cols.matrix.length == count + 1 && q.cols.matrix.head?.map Prod.fst == some nextName

def columnBatch (q : Cursor) (start : Nat) (nextName : String)
    (xs : List (String × List (String × Int))) : Bool :=
  let found := (q.cols.matrix.reverse.drop start).take xs.length
  found.map (fun p => (p.1, p.2.reverse)) == xs &&
    xs.all (fun p => !p.2.isEmpty && p.1 != nextName && q.cols.integers.has p.1 &&
      p.2.all (fun t => q.rules.names.has t.1))
"""


def columns_before_change(raw, count):
    """Propose complete columns up to, but excluding, the next active column."""
    from io import BytesIO
    if type(count) is not int or count < 1:
        raise ValueError("positive column count required")
    stage = obj = None
    columns = []
    for i, line in enumerate(BytesIO(raw), 1):
        if not line.strip() or line.startswith(b"*"):
            continue
        parts = line.decode("ascii").split()
        if not line.startswith(b" "):
            stage = parts[0]
        elif stage == "ROWS" and parts[0] == "N":
            obj = parts[1]
        elif stage == "COLUMNS" and parts[1] != "'MARKER'":
            name, *fields = parts
            if not columns or name != columns[-1][0]:
                if len(columns) == count:
                    if not obj:
                        raise ValueError("missing objective")
                    return dict(lines=i, objective=obj, next=name, columns=columns)
                columns.append((name, []))
            if len(fields) not in (2, 4):
                raise ValueError("expected one or two coefficients")
            columns[-1][1].extend((r, int(v)) for r, v in zip(fields[::2], fields[1::2]))
    raise ValueError("no change of column")


def first_column(raw):
    result = columns_before_change(raw, 1)
    (first, entries), = result.pop("columns")
    return dict(**result, first=first, entries=entries)


def batch_claims(observation, previous, width, *, shared=False):
    columns = observation["columns"]
    obj = json.dumps(observation["objective"])
    following = json.dumps(observation["next"])
    claims = [f"columnBoundary q {obj} {following} {len(columns)} = true"]
    definitions = [""]
    for start in range(0, len(columns), width):
        values = []
        for name, entries in columns[start:start+width]:
            terms = ",".join(f"({json.dumps(r)},({v}))" for r,v in entries)
            values.append(f"({json.dumps(name)},[{terms}])")
        literal = "["+",".join(values)+"]"
        if shared:
            # Keep exact data in the audited batch module. The root imports
            # that module and uses the very same transparent constant.
            name = f"expectedColumns{start}"
            definitions.append(f"def {name} : List (String × List (String × Int)) := {literal}\n")
            literal = name
        else:
            definitions.append("")
        claims.append(f"columnBatch q {start} {following} {literal} = true")
    helpers = []
    for i, claim in enumerate(claims):
        name = f"observed{i}"
        body = blocks.OPTIONS+"open ORProof.SparseStream\n"
        body += definitions[i]
        body += f"theorem {name} : {claim.replace(' q ', ' '+previous+' ',1)} := by decide +kernel"
        helpers.append(("columns",[name],body,["scan"]))
    result = " ∧\n    ".join(claims)
    names = [item[1][0] for item in helpers]
    proof = f"""
theorem columnsFromBytes : ∃ ts q, lex rawInput = .ok ts ∧ Prefix ts q ∧
    {result} :=
  ⟨recordsIn,{previous},prefixFromBytes.1,prefixFromBytes.2.1,{','.join(names)}⟩"""
    return helpers, proof


def partition(prefix, split):
    if split is None:
        return blocks.records(prefix,32)
    lines = prefix.split(b"\n")
    if not 0 < split < len(lines):
        raise ValueError("split outside prefix")
    return blocks.records(b"\n".join(lines[:split]),32)+blocks.records(b"\n".join(lines[split:]),32)


def plan(prefix, observation=None, split=None, width=16, *, records=False):
    if width < 1:
        raise ValueError("positive column batch size required")
    many = observation is not None and "columns" in observation
    chunks = partition(prefix, split)
    body = next(packed.modules([],{},1))[2]
    for name in ("SparseStream","SparseBlocks","SparseStages","SparseAssembly"):
        body += (packed.LIB/(name+".lean")).read_text(encoding="utf8")
    names = ["ORProof.SparseStream.advance","ORProof.SparseStream.join"]
    if records:
        body += (packed.LIB/"SparseRecords.lean").read_text(encoding="utf8")
        names[:0] = ["ORProof.SparseRecords.line","ORProof.SparseRecords.scan"]
    lib = ("library",names,
           body+PROPOSE+(OBSERVE_BATCH if many else OBSERVE if observation else ""),[])
    leaves = []
    for i in range(0,len(chunks),4):
        group = range(i,min(i+4,len(chunks)))
        parts, decls = [], []
        for j in group:
            if records and record_bytes.eligible(chunks[j]):
                parts.append(record_bytes.declaration(j,chunks[j]))
                decls.append(f"boundBytes{j}")
            else:
                parts.append(blocks.byte_chunk(j,chunks[j]))
            decls.append(f"scan{j}")
        leaves.append(("bytes",decls,blocks.OPTIONS+"\n".join(parts),[lib[1][-1]]))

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
    if many:
        helpers, proof = batch_claims(observation, previous, width)
        edges.extend(helpers)
        deps.extend(item[1][-1] for item in helpers)
        finish += proof
        names.append("columnsFromBytes")
    elif observation:
        args = " ".join(json.dumps(observation[key]) for key in ("objective","first","next"))
        terms = ",".join(f"({json.dumps(r)},({v}))" for r,v in observation["entries"])
        finish += f"""
theorem firstColumnFromBytes : ∃ ts q, lex rawInput = .ok ts ∧ Prefix ts q ∧
    firstColumn q {args} [{terms}] = true :=
  ⟨recordsIn,{previous},prefixFromBytes.1,prefixFromBytes.2.1,by decide +kernel⟩"""
        names.append("firstColumnFromBytes")
    root = ("prefix",names,finish,deps)
    return [[lib],leaves,[scan],edges,[root]]


def replay(raw,lines,out,jobs=1,*,column=False,split=None,columns=None,width=16,records=False):
    start = perf_counter()
    if column and columns is not None:
        raise ValueError("choose one column observation")
    observation = first_column(raw) if column else None
    if columns is not None:
        observation = columns_before_change(raw, columns)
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
    waves = plan(prefix,observation,split,width,records=records)
    graph,version,_ = packed.audit(prefix,out,jobs,waves,None)
    result = dict(status="kernel_prefix",scope="mps_byte_prefix",original_model_kernel_proof="open",
                  source=packing.digest(raw),prefix=packing.digest(prefix),bytes=end,lines=lines,
                  windows=sum(item[0]=="stream" for item in waves[-2]),
                  modules=graph,toolchain=version,seconds=perf_counter()-start)
    if records:
        chunks = partition(prefix, split)
        fallback = [i for i,c in enumerate(chunks) if not record_bytes.eligible(c)]
        result["record_encoding"] = dict(encoded=len(chunks)-len(fallback),fallback_indices=fallback,
                                         max_bytes=record_bytes.MAX_BYTES)
    if columns is not None:
        result.update(status="kernel_columns",observation=observation,width=width,columns=columns)
    elif observation:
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
    mode.add_argument("--columns",type=int)
    p.add_argument("--width",type=int,default=16)
    p.add_argument("--split",type=int)
    p.add_argument("--records",action="store_true",help="prove indented ASCII records via field lengths")
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--jobs",type=int,default=1)
    a = p.parse_args()
    doc = replay(packing.read(a.model),a.lines,a.out,a.jobs,column=a.first_column,split=a.split,
                 columns=a.columns,width=a.width,records=a.records)
    print(json.dumps({k:v for k,v in doc.items() if k!="modules"}))
