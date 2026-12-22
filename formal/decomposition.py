"""Reconstruct shared-capacity cuts and master coverage from the original JSON in Lean."""
import json

from core.analysis.decomposition import reconstruct
from core.math import identity, scalar
from core.revision import require
from core.wire import MODULE, REPORT
from formal import kernel


def literal(raw):
    return json.dumps(raw, ensure_ascii=False)


def data(obj):
    return literal(REPORT.encode(obj, "/proof").decode())


def render(raw, submitted, answer):
    names = ["ORProof.Benders.Model."+d for d in
             ("capacityCut", "costCut", "recourse", "roomBound", "floorBound", "globalBound")]
    scale = answer["scale"]
    code = f"""import ORProof.Benders
open ORProof.Benders
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def original := readAssignment {literal(raw)} {scale}
def cuts := readCuts {data(answer["cuts"])}
theorem checkedCuts : cuts.all original.validCut = true := by decide +kernel
theorem allOpenings (c : Cut) (mem : c ∈ cuts) (y : Opening) (x : Matrix)
    (ok : original.feasible y x = true) : original.bound c y ≤ original.total y x :=
  Model.costCut ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp checkedCuts c mem)).1 ok
theorem allOrigins (c : Cut) (mem : c ∈ cuts) (p : Plan) (source : c.origin = some p) :
    original.feasible p.y p.x = true ∧
    ∀ f, original.feasible p.y f = true → original.total p.y p.x ≤ original.total p.y f :=
  Model.recourse (List.all_eq_true.mp checkedCuts c mem) source
"""
    names.extend(["checkedCuts", "allOpenings", "allOrigins"])
    if answer["plan"] is not None:
        n, d = answer["value"]
        code += f"""def solution := readPlan {data(answer["plan"])}
def regions := readCover {data(answer["cover"])}
def price : Int × Int := ({n},{d})
theorem primal : original.priced solution price = true := by decide +kernel
theorem exhaustive :
    original.closed cuts (original.total solution.y solution.x) [] original.sites regions = true :=
  by decide +kernel
theorem globalOptimum :
    original.feasible solution.y solution.x = true ∧ 0 < original.scale ∧ 0 < price.2 ∧
    price.1 * original.scale = original.total solution.y solution.x * price.2 ∧
    ∀ y x, original.feasible y x = true →
      original.total solution.y solution.x ≤ original.total y x :=
  Model.optimum primal checkedCuts exhaustive
"""
        names.extend(["ORProof.Benders.Model.optimum", "primal", "exhaustive", "globalOptimum"])
    else:
        code += """theorem noAssignment : ∀ y x, original.feasible y x ≠ true :=
  Model.infeasible (by decide +kernel)
"""
        names.extend(["ORProof.Benders.Model.infeasible", "noAssignment"])
    if submitted is not None:
        code += f"""def witness := readFeasible {literal(submitted)} {scale}
theorem submittedFeasible :
    original.recovered witness.1 = true ∧ original.total witness.1.y witness.1.x = witness.2 :=
  by decide +kernel
"""
        names.append("submittedFeasible")
    code += "".join(f"run_cmd ORProof.audit `{name}\n" for name in names)
    return code, names


def certify(raw, submitted, answers):
    scope = MODULE.parse(raw, "/task")
    candidate = MODULE.parse(submitted, "/candidate") if submitted is not None else None
    require(submitted is None or type(candidate) is dict, "E_TYPE", "/candidate", "object", "invalid")
    m = reconstruct(scope, candidate, answers)
    answer = answers[0]
    code, names = render(raw, submitted, answer)
    version = kernel.build(kernel.ROOT)
    built = kernel.lake(kernel.ROOT, "build", "ORProof.Benders")
    require(built.returncode == 0, "E_KERNEL", "/build", "compiled cut checker", "failed")
    status, axioms, _ = kernel.audited_module(kernel.ROOT, code, names)
    require(status == "accepted", "E_KERNEL", "/decomposition", "complete Lean proof", status)
    value = None
    if candidate is not None:
        q = scalar("Rat", candidate["value"], "/candidate/value")
        value = [q.numerator, q.denominator]
    return dict(toolchain=version, module=kernel.digest(code), axioms=axioms,
                task=identity(scope["schema"], scope), sites=list(m.capacity), customers=list(m.demand),
                scope="shared_capacity_integer_transport", cut_domain="all_binary_openings",
                candidate_value=value, candidate_claim="feasible" if candidate else "absent",
                conclusion="global_optimum" if answer["plan"] is not None else "infeasible",
                translation="host_and_lean_json", implementation_refinement="open",
                parallel_execution="open", pricing_completeness="open")
