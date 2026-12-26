"""Compare immediate-parent reuse against a second cold proof of the revised prefix."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from time import perf_counter

from core.math import identity
from formal import family_parts, kernel
from orproof import blocks, frame, packed, packing
from tests.p7 import record_bytes, span_prefix, stream_prefix


def generators():
    files = [Path(__file__)] + [Path(m.__file__) for m in
             (span_prefix,stream_prefix,record_bytes,blocks,frame,packed,packing,kernel,family_parts)]
    return {p.name:packing.digest(p.read_bytes()) for p in files}


class Parts:
    """Build a fresh graph for the requested bytes. No untrusted module imports."""
    def __init__(self, raw, goal):
        self.source = packing.digest(raw)
        prefix,lines,obs = span_prefix.prepare(raw,goal["lines"],goal["columns"])
        self.waves,index = span_prefix.plan(prefix,obs,goal["split"],goal["width"])
        self.claim = dict(source=self.source,prefix=packing.digest(prefix),bytes=len(prefix),
                          lines=lines,observation=obs,ranges=index)
        self.names = [n for wave in self.waves for _,ns,_,_ in wave for n in ns]
        if not kernel.valid_declarations(self.names):
            raise ValueError("invalid audit names")

    def modules(self, raw, names, scope):
        if packing.digest(raw) != self.source or names != self.names:
            raise ValueError("wrong source or declarations")
        prior = {}
        for wave in self.waves:
            current = {}
            for stage,decls,body,deps in wave:
                parents = [prior[name] for name in deps]
                code = "".join(f"import Part{k}\n" for k in parents)
                code += (packed.OPTIONS if parents else "")+body+"\n"
                code += "".join(f"run_cmd ORProof.audit `{n}\n" for n in decls)
                node = dict(stage=stage,declarations=decls,parents=parents,
                            source=kernel.digest(code),scope=scope)
                # Even an edit after the cut belongs to a different source file.
                if stage == "prefix":
                    node["claim"] = identity("span-claim.v1",self.claim)
                node["key"] = identity("span-part.v1",node)
                current[decls[-1]] = node["key"]
                yield node,code
            prior.update(current)


def audit(session,raw,goal,version):
    start = perf_counter()
    parts = Parts(raw,goal)
    status,ax = session.audit(parts,raw,parts.names,goal,version)
    if status != "accepted" or not kernel.valid_audit(parts.names,ax):
        raise ValueError("incomplete span audit")
    evidence = dict(claim=parts.claim,modules=session.graph,axioms=ax)
    return dict(evidence=evidence,reused=list(session.reused),seconds=perf_counter()-start)


def compare(warm,cold):
    if cold["reused"] or warm["evidence"] != cold["evidence"]:
        raise ValueError("revised graph, statement or axiom mismatch")


def run(before,after,out,*,lines=None,columns=None,split=None,width=16):
    goal = dict(lines=lines,columns=columns,split=split,width=width)
    out.mkdir(parents=True,exist_ok=False)
    version = kernel.build(kernel.ROOT)
    built = kernel.lake(kernel.ROOT,"build","ORProof.Mps")
    if built.returncode:
        raise RuntimeError(built.stdout[-1000:])
    binding = dict(mode="ordered-span.v1",generators=generators())
    with TemporaryDirectory() as work:
        session = family_parts.Session(Path(work),binding)
        old = audit(session,before,goal,version)
        warm = audit(session,after,goal,version)
    with TemporaryDirectory() as work:
        cold = audit(family_parts.Session(Path(work),binding),after,goal,version)
    compare(warm,cold)
    if binding["generators"] != generators() or kernel.build(kernel.ROOT) != version:
        raise ValueError("generator or toolchain changed during replay")
    result = dict(scope="mps_byte_prefix",original_model_kernel_proof="open",
                  toolchain=version,binding=binding,goal=goal,parent=old,revised=warm,
                  cold=cold,cold_checked=True)
    (out/"comparison.json").write_bytes((json.dumps(result,indent=2)+"\n").encode())
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("parent",type=Path)
    p.add_argument("revised",type=Path)
    p.add_argument("--out",type=Path,required=True)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--lines",type=int)
    mode.add_argument("--columns",type=int)
    p.add_argument("--width",type=int,default=16)
    p.add_argument("--split",type=int)
    a = p.parse_args()
    d = run(packing.read(a.parent),packing.read(a.revised),a.out,lines=a.lines,
            columns=a.columns,width=a.width,split=a.split)
    for tag in ("parent","revised","cold"):
        r = d[tag]
        print(tag,len(r["evidence"]["modules"]),len(r["reused"]),round(r["seconds"],2))
