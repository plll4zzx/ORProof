"""Propose one bad row in Lean. Only a complete audited module permits feedback."""
import json
from pathlib import Path

from orproof import packing
from tests.p7 import price_obligations as po

LIB = Path(__file__).resolve().parents[2]/"library/p7/SparseViolation.lean"
MARK = "ORPROOF_VIOLATION "


def module(raw,xs):
    if type(xs) is not list or any(type(x) is not int for x in xs):
        raise ValueError("expected integer output")
    text = json.dumps(raw.decode("ascii"))
    point = json.dumps(json.dumps(xs))
    goals = [dict(name="mapping",depends=[],claim="decode bytesIn = .ok inputModel"),
             dict(name="badRow",depends=["mapping"],
                  claim=f"ORProof.SparseViolation.Violated bytesIn inputModel {xs} offending"),
             dict(name="resultFromBytes",depends=["mapping","badRow"],
                  claim=f"∃ original, decode bytesIn = .ok original ∧ "
                        f"ORProof.SparseViolation.Violated bytesIn original {xs} offending")]
    source = po.library()+LIB.read_text(encoding="utf8")+f"""
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000
open ORProof.SparseDual ORProof.SparseBytes ORProof.SparsePricing ORProof.SparseViolation
def bytesIn : List Nat := {list(raw)}
noncomputable def inputModel : Model := readSparse {text}
def offending : ORProof.SparseViolation.Witness := readViolation {text} {point}
theorem mapping : {goals[0]["claim"]} :=
  checkedEq _ _ (by decide +kernel)
theorem badRow : {goals[1]["claim"]} :=
  ORProof.SparseViolation.refute (by first | decide +kernel | fail "ORPROOF_BAD_ROW")
theorem resultFromBytes : {goals[2]["claim"]} :=
  ⟨inputModel,mapping,badRow⟩
run_cmd ORProof.audit `ORProof.SparseViolation.refute
run_cmd ORProof.audit `mapping
run_cmd ORProof.audit `badRow
run_cmd ORProof.audit `resultFromBytes
#eval IO.println ("{MARK}" ++ (Lean.toJson offending).compress)
"""
    return goals,source


def witness(log):
    records = [line[len(MARK):] for line in log.splitlines() if line.startswith(MARK)]
    if len(records)!=1:
        raise ValueError("missing or ambiguous violation output")
    result = json.loads(records[0],object_pairs_hook=packing.unique)
    po.fields(result,["index","name","side","residual"])
    po.number(result["index"],True)
    if (type(result["name"]) is not str or not result["name"] or
            result["side"] not in ("E+","E-","L","G","lo","hi") or
            po.number(result["residual"],True)==0):
        raise ValueError("invalid violation record")
    return result
