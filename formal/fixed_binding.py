"""Compose fixed-source correspondence with a proof for the actual interpreter exit."""
from core.information import revelation
from core.math import identity
from core.revision import require
from formal import delivery
from formal.semantics import certify as check_fixed


def certify(current, execution, verify_exit):
    projection = current.projection
    evidence = check_fixed(projection.expected, candidate=projection.proposed,
                           information=revelation(projection.expected))
    timing = evidence["information"]
    require(timing["decision_stage"] == 0 and timing["feasible"] == bool(execution["projection"]["common"]),
            "E_EVIDENCE", "/fixed/information", "one decision before observation", timing)
    require(evidence["scope"]["ir"] == projection.fixed.id and
            evidence["scope"]["contract"] == current.analysis.contract.id,
            "E_SCOPE", "/fixed/ir", "same typed task", "different")
    exit_proof = point = None
    if execution["output"]["kind"] == "solution":
        require(evidence["status"] == "instance_optimal", "E_EVIDENCE",
                "/fixed/status", "feasible projected problem", evidence["status"])
        # Enumeration can pick another optimum. Prove the actual returned point too.
        exit_proof = verify_exit(current, execution)
        point = exit_proof["point"]
    else:
        require(evidence["status"] == "instance_infeasible" and
                execution["output"]["kind"] == "infeasible", "E_EVIDENCE",
                "/fixed/status", "infeasible projected problem", evidence["status"])
    checked = execution["projection"]
    original = delivery.certify(projection, point, checked["decision"])
    require(original["conclusion"] == checked["status"] and
            original["allocation"] == current.sources["instance"]["sha256"] and
            original["submitted"] == current.sources["problem"]["sha256"],
            "E_EVIDENCE", "/delivery", "matching source documents and conclusion", "different")
    result = dict(status="proved", scope="original_common_feasibility", task=current.task_ref,
                  contrast="hypothetical_full_revelation",
                  revision=current.id, binding=projection.id, point=point, family="open",
                  module=original["module"], checked_points=evidence["result"]["points"],
                  correspondence=evidence, decision=exit_proof, source_relation="lean_exact_projection",
                  original=original,
                  business_optimality="open", publication="withheld")
    return dict(result, id=identity("orproof.projected-exit.v1", result))
