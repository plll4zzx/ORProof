"""Replay a complete integer branch certificate against the original MPS."""
import argparse
import json
from pathlib import Path
from formal import kernel
from . import packing, sparse_bytes


def generate(raw, certificate):
    doc = json.loads(certificate,object_pairs_hook=packing.unique)
    if type(doc) is not dict or doc.get("model_sha256")!=packing.digest(raw):
        raise ValueError("branch certificate model mismatch")
    infeasible = set(doc)=={"model_sha256","tree"}
    if not infeasible and set(doc)!={"model_sha256","point","value","bound","tree"}:
        raise ValueError("branch certificate model mismatch")
    integer = packing.integer
    def terms(pairs):
        if type(pairs) is not list:
            raise ValueError("expected list of pairs")
        result = []
        for pair in pairs:
            if not isinstance(pair,list) or len(pair)!=2 or integer(pair[0])<0:
                raise ValueError("invalid sparse pair")
            result.append((pair[0],integer(pair[1])))
        return result

    def indices(pairs):
        ids = terms(pairs)
        if any(w<=0 for _,w in ids):
            raise ValueError("positive row weights required")
        return ids

    if not infeasible and type(doc["point"]) is not list:
        raise ValueError("expected point coordinates")
    point = [1]+[integer(i) for i in doc.get("point",[])]
    z,u = integer(doc.get("bound",1)),integer(doc.get("value",0))
    text = raw.decode("ascii")
    if any(not (32<=ord(c)<=126 or c in "\r\n") for c in text):
        raise ValueError("expected ASCII lines")
    source = [sparse_bytes.library(),(sparse_bytes.LIB/"SparseBranch.lean").read_text(encoding="utf8"),
              f"""open ORProof.SparseBranch ORProof.SparseBytes ORProof.SparseDual
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000
def rawInput : List Nat := {list(raw)}
def root : Model := readSparse {json.dumps(text)}
def answer : Point := fun i => ({point} : List Int)[i]?.getD 0
theorem original : decode rawInput = .ok root :=
  compose _ (readTokens {json.dumps(text)}) (readLayout {json.dumps(text)}) _
    (checkedEq _ _ (by decide +kernel)) (checkedEq _ _ (by decide +kernel))
    (checkedEq _ _ (by decide +kernel))
"""]
    if not infeasible:
        source.append(f"""theorem feasible : Feasible root answer := by
  have size : root.names.length = {len(point)-1} := by decide +kernel
  exact (semantic root (root.rows.map fun r => (0,r)) (by decide +kernel) answer).mp
    ⟨by decide +kernel,fun _ => by decide +kernel, by decide +kernel⟩
""")
    proofs = []
    def rows(items):
        if type(items) is not list or any(integer(i)<0 for i in items):
            raise ValueError("invalid row selection")
        return items

    def visit(node,parent,z):
        if type(node) is not dict:
            raise ValueError("branch node")
        keys = set(node)
        checks = "(by decide +kernel)"
        if keys=={"keep","next"}:
            ids = rows(node["keep"])
            name = f"m{len(source)}S"
            source.append(f"def {name} := submodel {parent} {ids} {parent}.objective")
            child = visit(node["next"],name,z)
            body = f"relax {parent} {ids} ({z}) {child}"
        elif keys=={"sum"}:
            a,b = node["sum"]
            def part(q):
                if set(q)!={"rows","cost","bound","tree"}:
                    raise ValueError("invalid submodel")
                ids,c,t = rows(q["rows"]),terms(q["cost"]),integer(q["bound"])
                name = f"m{len(source)}D"
                source.append(f"def {name} := submodel {parent} {ids} {c}")
                return ids,c,t,visit(q["tree"],name,t)
            i,c,s,l = part(a)
            j,d,t,r = part(b)
            body = f"decompose {parent} {i} {j} {c} {d} ({s}) ({t}) ({z}) {checks} {checks} {l} {r}"
        elif keys=={"split","at","left","right"}:
            c,t = terms(node["split"]),integer(node["at"])
            prefix = f"m{len(source)}"
            source.append(f"def {prefix}L := restrict {parent} ((0,-({t}))::{c})")
            source.append(f"def {prefix}R := restrict {parent} ((0,({t})+1)::scale (-1) {c})")
            l = visit(node["left"],prefix+"L",z)
            r = visit(node["right"],prefix+"R",z)
            body = f"ORProof.SparseBranch.split {parent} {c} ({t}) ({z}) {l} {r}"
        elif keys=={"weights","contradiction"}:
            body = (f"ORProof.SparseBranch.empty {parent} ({z}) {indices(node['weights'])} "
                    f"({integer(node['contradiction'])}) {checks} {checks}")
        elif keys in ({"weights","factor","numerator"},{"weights","factor","numerator","cut","lower","next"}):
            ids = indices(node["weights"])
            k,b = integer(node["factor"]),integer(node["numerator"])
            if "cut" in node:
                c,t = terms(node["cut"]),integer(node["lower"])
                name = f"m{len(source)}C"
                source.append(f"def {name} := restrict {parent} ((0,({t}))::scale (-1) {c})")
                child = visit(node["next"],name,z)
                body = f"addCut {parent} ({z}) {ids} {c} ({k}) ({b}) ({t}) {checks} {checks} {checks} {child}"
            else:
                body = f"prune {parent} ({z}) {ids} ({k}) ({b}) {checks} {checks} {checks}"
        else:
            raise ValueError("incomplete branch or unexpected node")
        name = f"proof{len(proofs)}"
        proofs.append(name)
        source.append(f"theorem {name} : Bound {parent} ({z}) := {body}")
        return name
    if infeasible:
        source.append("def zeroModel := zeroCost root")
        proof = visit(doc["tree"],"zeroModel",1)
        source.append(f"""theorem branchEnd : ∃ m, decode rawInput = .ok m ∧ ∀ x, ¬Feasible m x :=
  ⟨root,original,unsat root {proof}⟩""")
        names = ["original",*proofs,"branchEnd"]
    else:
        proof = visit(doc["tree"],"root",z)
        source.append(f"""theorem branchEnd : ∃ m, decode rawInput = .ok m ∧ Feasible m answer ∧
    dot answer m.objective = ({u} : Int) ∧ Bound m ({z}) :=
  ⟨root,original,feasible,by decide +kernel,{proof}⟩""")
        names = ["original","feasible",*proofs,"branchEnd"]
    source.extend(f"run_cmd ORProof.audit `{n}" for n in names)
    return "\n".join(source)+"\n",names


def prove(raw,certificate,out):
    code,names = generate(raw,certificate)
    out.mkdir(parents=True,exist_ok=False)
    (out/"Replay.lean").write_bytes(code.encode())
    version = kernel.build(kernel.ROOT)
    build = kernel.lake(kernel.ROOT,"build","ORProof.Mps")
    if build.returncode:
        raise RuntimeError(build.stdout[-500:])
    status,axioms,log = kernel.audited_module(kernel.ROOT,code,names)
    (out/"lean.log").write_bytes(log.encode())
    doc = json.loads(certificate)
    r = dict(status="open",audit=status,axioms=axioms,toolchain=version,
             model=packing.digest(raw),certificate=packing.digest(certificate),module=kernel.digest(code))
    if status=="accepted" and "point" not in doc:
        r.update(status="kernel_infeasible")
    elif status=="accepted":
        r.update(status="kernel_optimal" if doc["bound"]==doc["value"] else "kernel_bounds",
                 lower=doc["bound"],upper=doc["value"])
    (out/"report.json").write_bytes((json.dumps(r,indent=2)+"\n").encode())
    return r


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model",type=Path)
    parser.add_argument("certificate",type=Path)
    parser.add_argument("--out",type=Path,required=True)
    args = parser.parse_args()
    result = prove(packing.read(args.model),args.certificate.read_bytes(),args.out)
    print(json.dumps(result,indent=2))
    raise SystemExit(int(result["audit"]!="accepted"))
