"""Rebuild the obligations of a binary vector exit before the producer emits Lean."""
from copy import deepcopy
from fractions import Fraction
import json

from core.contracts import violation
from core.math import canonical, identity
from core.revision import require
from formal import kernel, vector_task
from formal.expected import Expectations, literal


def prepare(current, execution, comparison):
    """Use the finite comparison already charged to this run. No fourth domain scan."""
    docs = dict(current.documents)
    roles = ("problem", "instance", "contract")
    inputs = {role: current.sources[role]["sha256"] for role in roles}
    for role in roles:
        require(role in docs and kernel.digest(docs[role]) == inputs[role], "E_VERSION", "/imports/"+role,
                "bound document", "different")
    require("units" in docs, "E_VERSION", "/units", "unit declaration", "missing")
    point = deepcopy(execution["output"]["point"])
    evaluation = current.instance.evaluate(point)
    goal = current.analysis.guarantee
    require(evaluation.feasible and comparison.status == "instance_checked", "E_SCOPE", "/decision",
            "complete finite comparison", comparison.status)
    value, best, ref = evaluation.objective, comparison.optimum, comparison.benchmark
    key = current.instance.problem.decisions[0].name
    xs, witness = point[key], dict(comparison.witness)[key]
    require(all(type(x) is int and x in (0, 1) for x in (*xs, *witness)) and
            all(type(x) is int for x in (value, best, ref)) and comparison.total == 2**len(xs),
            "E_DOMAIN", "/vector", "integer binary profile", "different")
    met = violation(goal, evaluation.direction, value, ref) <= 0
    require(execution["status"] == ("execution_checked" if met else "counterexample"),
            "E_EVIDENCE", "/exit", "matching contract verdict", "different")

    checks = Expectations()
    checks.require("VectorTask", "certifyValue", "certifyExit", "evalDomain", "evaluateDomain", "referenceDomain")
    # These helper proofs are audited separately. The source meaning theorem
    # below checks all binary assignments, including the infeasible ones.
    checks.library.update(f"point{i}" for i in range(comparison.total))
    checks.library.update(("attained", "extremum", "referenceValid", "returnedPoint"))
    checks.library.add("verifiedExit" if met else "violatedExit")
    if goal.kind == "ratio":
        checks.library.update(("nonnegative", "nonnegativeReference"))
    lemma = None
    if met:
        rule = ("Optimization.close" if goal.kind == "optimal" else
                "ratio_of_lower" if evaluation.direction == "minimize" else "ratio_of_upper")
        checks.library.update(("ORProof."+rule, "liftedExit"))
        entry = rule.split(".")[-1]+"@1"
        lemma = dict(entry=entry, revision=dict(current.library_refs).get(entry), theorem="ORProof."+rule)

    args = " ".join(f"i{i}" for i in range(len(xs)))
    prefix = f"∀ ({args} : Fin 2), " if xs else ""
    bits = "["+",".join(f"(i{i}.val : Int)" for i in range(len(xs)))+"]"
    labels = literal(json.dumps(current.units, ensure_ascii=False, sort_keys=True))
    checks.data("vectorSource", "Model", "readVectorModel "+" ".join(literal(docs[k]) for k in roles))
    terms = literal(json.dumps(vector_task.reify(current), ensure_ascii=False, separators=(",", ":")))
    checks.data("vectorIR", "String", "readVectorIR "+terms)
    checks.data("vectorUnits", "UnitSource", "readVectorUnits "+literal(docs["units"]))
    checks.theorem("sourceUnitLabels", f"vectorUnits.signature = readVectorIR {labels}")
    checks.theorem("sourceUnits", "unitsConsistent vectorSource vectorUnits = true")
    checks.theorem("sourceIdentity", "vectorSource.signature = vectorIR")
    checks.theorem("sourceDimension", f"vectorSource.size = {len(xs)}")
    checks.theorem("sourceMeaning", f"{prefix}evaluate vectorSource {bits} = some (feasible {args},cost {args})")
    checks.theorem("sourceDomain", f"{prefix}ModelDomain vectorSource {bits}")
    checks.theorem("sourceOptimum", f"Optimum vectorSource {json.dumps(witness)} ({best})")
    checks.theorem("sourceReference", f"lowerOrUpper vectorSource ({best}) = some benchmark")
    checks.theorem("sourceReferenceDomain", "∀ t, vectorSource.bound = some t → Domain vectorSource [] [] t")
    checks.theorem("sourceExit", f"Exit vectorSource {json.dumps(xs)} ({value}) ({best}) ({ref}) {str(met).lower()}")

    cost, optimum, benchmark = (canonical(Fraction(x)) for x in (value, best, ref))
    result = dict(status="proved" if met else "refuted", scope="instance_decision", point=point,
                  direction=evaluation.direction, objective=cost, optimum=optimum, benchmark=benchmark,
                  checked_points=comparison.total, unit=1, lemma=lemma,
                  source_check=vector_task.evidence(docs, inputs))
    return checks, result


def bind(claim, code, names, result):
    checks, expected = claim
    require(identity("vector-output", result) == identity("vector-output", expected),
            "E_EVIDENCE", "/proof", "bound vector exit", "different")
    module, declarations = checks.attach(code, names)
    source = result["source_check"]
    source["host_claims"] = dict(inputs=["vectorSource", "vectorIR", "vectorUnits"],
                                 statements=checks.goals, comparison="elaborated_before_unfolding")
    source["libraries"]["Expected"] = kernel.digest((kernel.ROOT/"ORProof/Expected.lean").read_text(encoding="utf8"))
    return module, declarations
