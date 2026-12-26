"""Kernel-checked raw ASCII MPS to optimality for bounded integer models."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from core.math import Diagnostic
from core.mps import translate
from formal import kernel, mps

DECODER = Path(__file__).resolve().parents[1]/"library/p7/RawMps.lean"


def generate(raw, witness, bound=None):
    ir = translate(raw)
    module,names = mps.generate(raw,ir,witness)
    point,value = witness["point"],witness["value"]
    if len(point)!=len(ir.order):
        raise ValueError("expected one integer per MPS column")
    pattern = "_"
    for i in reversed(range(len(point))):
        pattern = f"_ | ⟨x{i}, {pattern}⟩"
    if bound is None:
        bound = value
    if type(bound) is not int:
        raise ValueError("expected integer bound")
    raw_literal = list(raw)
    source = DECODER.read_text(encoding="utf8")+"\n"+module.split("\n",1)[1]
    source += f"""
set_option maxRecDepth 32000
set_option maxHeartbeats 32000000
def sourceBytes : List Nat := {raw_literal}
theorem decoded : RawMps.decodeBytes sourceBytes = .ok original := by rfl
theorem dual : ∀ p, (problem original).feasible () p →
    better original ({bound} : Int) (cost original p) = true := by
  intro p hp
  change inside original.variables p ∧ safe original p = true at hp
  rcases p with {pattern} <;>
    simp [original, inside, safe, accepts, dot, cost, better] at hp ⊢ <;> omega
theorem endToEnd : ∃ t : Task, RawMps.decodeBytes sourceBytes = .ok t ∧
    t = projected ∧ arithmetic = syntaxOf t ∧ valid t = true ∧
    (∀ ρ, arithmetic.accepts ρ = safe t (assignment t.variables ρ) ∧
      arithmetic.objective.eval ρ = cost t (assignment t.variables ρ)) ∧
    Possible t {point} ∧ cost t {point} = ({value} : Int) ∧
    (∀ p, (problem t).feasible () p → better t ({bound} : Int) (cost t p) = true) :=
  ⟨original, decoded, sameModel, sameTerms, wellFormed, semantics,
    feasibleCost.1, feasibleCost.2, dual⟩
"""
    extra = ["decoded","dual","endToEnd"]
    if bound==value:
        source += f"""
theorem optimalFromBytes : ∃ t : Task, RawMps.decodeBytes sourceBytes = .ok t ∧
    t = projected ∧ valid t = true ∧ (problem t).Optimal () {point} ∧
    cost t {point} = ({value} : Int) := by
  obtain ⟨t,rawEq,modelEq,_,validT,_,feasible,valueEq,allPoints⟩ := endToEnd
  exact ⟨t,rawEq,modelEq,validT,
    Optimization.close (problem t) allPoints feasible.2 valueEq,valueEq⟩
"""
        extra.append("optimalFromBytes")
    return source+"".join(f"run_cmd ORProof.audit `{name}\n" for name in extra), names+extra


def prove(raw,witness,out,bound=None):
    if bound is None:
        bound = witness["value"]
    source,names = generate(raw,witness,bound)
    out.mkdir(parents=True,exist_ok=False)
    (out/"Replay.lean").write_bytes(source.encode())
    version = kernel.build(kernel.ROOT)
    built = kernel.lake(kernel.ROOT,"build","ORProof.Mps")
    if built.returncode:
        raise RuntimeError(built.stdout[-1000:])
    status,axioms,log = kernel.audited_module(kernel.ROOT,source,names)
    (out/"lean.log").write_bytes(log.encode())
    claim = "kernel_optimal" if bound==witness["value"] else "kernel_bounds"
    result = dict(status=claim if status=="accepted" else "open",
                  audit=status,axioms=axioms,source_sha256=sha256(raw).hexdigest(),
                  module_sha256=sha256(source.encode()).hexdigest(),toolchain=version,
                  witness=witness,bound=bound,profile="bounded_integer_ascii_mps",trust="file bytes to literal, declared MPS semantics and Lean kernel")
    (out/"report.json").write_bytes((json.dumps(result,indent=2)+"\n").encode())
    return result


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model",type=Path)
    parser.add_argument("--point",nargs="+",type=int,required=True,help="MPS column order")
    parser.add_argument("--value",type=int,required=True)
    parser.add_argument("--out",type=Path,required=True)
    parser.add_argument("--bound",type=int,help="lower bound for min, upper for max. Default: prove optimality")
    a = parser.parse_args(argv)
    try:
        result = prove(a.model.read_bytes(),dict(point=a.point,value=a.value),a.out,a.bound)
    except (Diagnostic,ValueError,RuntimeError,OSError,subprocess.TimeoutExpired) as exc:
        parser.error(str(exc))
    print(json.dumps(result,indent=2))
    return int(result["audit"]!="accepted")


if __name__=="__main__":
    raise SystemExit(main())
