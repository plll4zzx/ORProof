"""Generate original-model Lean goals for unit binary incidence matrices."""
import json
from pathlib import Path

from formal import kernel

LIBRARY = Path(__file__).resolve().parents[1]/"library/p7/BinaryRows.lean"


def generate(raw,cover,rows,point,indices,width,lower,upper):
    if (type(cover) is not bool or not point or not all(type(v) is bool for v in point)
            or not all(type(v) is int and v>=0 for v in [rows,width,*indices])
            or not all(type(v) is int for v in (lower,upper))):
        raise ValueError("expected binary witness, natural indices and integer bounds")
    names = ["ORProof.BinaryRows."+n for n in ("subsetPick","addWeight","sparse","coverBound","packBound","join")]
    text = raw.decode("ascii")
    parts = [text[i:i+32768] for i in range(0,len(text),32768)]
    lines = ["import Lean","import ORProof.Audit",LIBRARY.read_text(encoding="utf8"),
             "open ORProof.BinaryRows","set_option maxHeartbeats 800000000",
             "set_option maxRecDepth 30000",
             "def model : Model := readBinaryRows "+json.dumps(parts),
             "def point : List Bool := "+json.dumps(point),
             "def candidate := pick model.cols point",
             "def prices : List Nat := "+(str(indices) if cover else f"List.range {rows}"),
             f"""theorem dimensions : model.rows = {rows} ∧ model.cols.length = {len(point)} ∧
    point.length = model.cols.length ∧ model.cover = {str(cover).lower()} := by decide +kernel
theorem feasibleCost : candidate.Sublist model.cols ∧ satisfies model candidate = true ∧
    cost model candidate = ({upper} : Int) := by
  exact ⟨subsetPick _ _, by decide +kernel, by decide +kernel⟩
theorem globalLower (xs : List Nat) (sub : xs.Sublist model.cols) (ok : satisfies model xs = true) :
    ({lower} : Int) ≤ cost model xs := by"""]
    if cover:
        lines.append(f"""  have bound := coverBound model prices dimensions.2.2.2 (by decide +kernel) xs sub ok
  have count : weight prices (2^model.rows-1) = {lower} := by decide +kernel
  rw [count] at bound
  exact bound""")
    else:
        lines.append(f"""  have bound := packBound model {rows} {width} dimensions.2.2.2 priceCert xs sub ok
  have count : (List.range {rows}).length = {rows} := List.length_range
  rw [count] at bound
  simp only [cost,dimensions.2.2.2, Bool.false_eq_true, ↓reduceIte]
  exact numerical _ bound""")
    if not cover:
        # Independent declarations keep the kernel reduction cache small.
        test = f"(fun a => decide (a < 2^{rows}) && enough {width} a)"
        chunks = range(0,len(point),8)
        certs = [f"theorem part{i} : ((model.cols.drop {i}).take 8).all {test} = true := by decide +kernel"
                 for i in chunks]
        certs.extend([f"theorem priceCert : model.cols.all {test} = true := by",
                      "  change (model.cols.drop 0).all _ = true"])
        for i in chunks:
            certs.extend([f"  refine ORProof.BinaryRows.join _ _ 8 part{i} ?_","  rw [List.drop_drop]"])
        certs.extend(["  decide +kernel",
                      f"theorem numerical (k : Nat) (h : {width} * k ≤ {rows}) : ({lower} : Int) ≤ -(k : Int) := by omega"])
        lines.insert(-2,"\n".join(certs))
        names.extend(["priceCert","numerical"])
    lines.append(f"""theorem originalBound (x : List Bool) (_ : x.length = model.cols.length)
    (ok : satisfies model (pick model.cols x) = true) :
    ({lower} : Int) ≤ cost model (pick model.cols x) :=
  globalLower _ (subsetPick _ _) ok""")
    names.extend(["dimensions","feasibleCost","globalLower","originalBound"])
    lines.extend(f"run_cmd ORProof.audit `{n}" for n in names)
    return "\n".join(lines)+"\n",names


def audit(raw,proposal,out):
    source,names = generate(raw,**proposal)
    (out/"Replay.lean").write_text(source,encoding="utf8")
    status,axioms,log = kernel.audited_module(kernel.ROOT,source,names)
    (out/"lean.log").write_text(log,encoding="utf8")
    return dict(status=status,module=kernel.digest(source),axioms=axioms)
