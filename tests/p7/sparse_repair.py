"""Sparse repair diagnostics on one runtime-projected MPS row.

No claim about a global solution, model infeasibility or byte correspondence.
Only Lean checks the two residuals and proves a changed term is necessary.
"""
import argparse
import json
from pathlib import Path
from time import perf_counter

from formal import kernel
from orproof import blocks, packing, sparse_bytes
from tests.p7 import machine_repair as repair
from tests.p7.machine_review import read, require
from tests.p7.machine_trial import artifacts, digest, encoded, write

DUAL = repair.LIB.with_name("SparseDual.lean")
MARK = "ORPROOF_ROW_CHANGE "


def protocol():
    return {p.name:packing.digest(p.read_bytes().replace(b"\r\n",b"\n"))
            for p in [DUAL,repair.LIB,Path(__file__),Path(blocks.__file__),
                      Path(sparse_bytes.__file__),Path(blocks.packing_proposal.__file__),Path(packing.__file__)]}


def project(raw,old,new,index):
    """Keep original 1-based coordinates, unit column 0 and explicit zeros."""
    require(type(index) is int and index>=0,"bad expanded row index")
    cert = encoded(dict(model_sha256=packing.digest(raw),scale=1,weights={},triangles=[]))
    # Use the same ordered expansion as the large integer certificate path.
    # The solution header is metadata only. Never use it to infer an objective.
    def point(data):
        first,_,tail = data.lstrip().partition(b"\n")
        require(len(first.split())==2 and first.split()[0]==b"=obj=","missing point header")
        return b"=obj= 0\n"+tail
    x,rows,_,_,_,_,_,columns,_ = blocks.normalize(raw,point(old),cert)
    require(index<len(rows),"unknown expanded row")
    row = rows[index][1]
    count = len(rows)
    del rows
    names,values,*_ = sparse_bytes.prepare(raw,point(new),cert)
    require(names==columns,"different column order")
    y = [1]+values
    terms = [dict(j=j,a=a,name=columns[j-1] if j else None,old=x[j],new=y[j]) for j,a in row]
    return dict(index=index,rows=count,columns=len(columns),terms=terms)


def module(projection):
    terms = projection["terms"]
    row = [(t["j"],t["a"]) for t in terms]
    def vector(key):
        return "".join(f'if j = {t["j"]} then ({t[key]}) else ' for t in terms if t[key])+"0"
    names = repair.LEMMAS+["positiveResidual","clearedResidual","rowChange"]
    code = DUAL.read_text(encoding="utf8")+"\n"+repair.LIB.read_text(encoding="utf8")
    code += f"""
open ORProof.SparseDual ORProof.SparseRepair
def termsIn : Row := {row}
def beforePoint (j : Nat) : Int := {vector("old")}
def afterPoint (j : Nat) : Int := {vector("new")}
theorem positiveResidual : 0 < dot beforePoint termsIn := by decide +kernel
theorem clearedResidual : dot afterPoint termsIn ≤ 0 := by decide +kernel
theorem rowChange : Progress beforePoint afterPoint termsIn ∧
    (locate beforePoint afterPoint termsIn).1 ≤ termsIn.length :=
  repair (by decide +kernel) positiveResidual clearedResidual
#eval IO.println ("{MARK}" ++ (Lean.toJson (locate beforePoint afterPoint termsIn)).compress)
"""
    code += "".join("run_cmd ORProof.audit `"+name+"\n" for name in names)
    return code,names


def run(raw,old,new,index,out,expect=None):
    request = dict(model=packing.digest(raw),before=packing.digest(old),after=packing.digest(new),
                   index=index,protocol=protocol(),scope="single_projected_row")
    pin = digest(request)
    if expect is not None:
        require(pin==expect,"different inputs, row or protocol")
    out.mkdir(parents=True,exist_ok=False)
    write(out/"request.json",encoded(request))
    start = perf_counter()
    projection = project(raw,old,new,index)
    write(out/"row.json",encoded(projection))
    code,names = module(projection)
    write(out/"Generated.lean",code.encode())
    projected = perf_counter()
    status,axioms,log = kernel.audited_module(kernel.ROOT,code,names)
    write(out/"audit.log",log.encode())
    result = dict(request=pin,status=status,axioms=axioms,projection="runtime",global_feasibility="open",
                  rows=projection["rows"],columns=projection["columns"],terms=len(projection["terms"]),
                  artifacts=artifacts(out))
    if status=="accepted":
        lines = [s[len(MARK):] for s in log.splitlines() if s.startswith(MARK)]
        require(len(lines)==1,"missing or ambiguous display")
        steps,(j,a) = json.loads(lines[0])
        require(type(steps) is int and 0<steps<=len(projection["terms"]),"invalid display index")
        term = projection["terms"][steps-1]
        require((term["j"],term["a"])==(j,a),"different display term")
        result.update(display=term,inspected=steps)
    write(out/"report.json",encoded(result))
    write(out.parent/(out.name+"-times.json"),encoded(dict(total=perf_counter()-start,projection=projected-start)))
    return result


def pair(model,before,after,index,out,expect=None):
    out.mkdir(parents=True,exist_ok=False)
    version = kernel.build(kernel.ROOT)
    write(out/"version.txt",version.encode())
    def check(tag,pin):
        return run(model.read_bytes(),before.read_bytes(),after.read_bytes(),index,out/tag,pin)
    first = check("initial",expect)
    second = check("cold",first["request"])
    require(first==second and read(out/"initial"/"report.json")==second,"cold replay mismatch")
    return second


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("model","before","after","out"):
        parser.add_argument(name,type=Path)
    parser.add_argument("--row",type=int,required=True)
    parser.add_argument("--expect")
    a = parser.parse_args()
    print(json.dumps(pair(a.model,a.before,a.after,a.row,a.out,a.expect)))
