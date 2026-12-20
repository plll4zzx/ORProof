"""Lean checks the action taken at each host-produced gate, including refusals."""
import json

from core.math import Diagnostic, identity
from formal import kernel
from formal.semantics import _literal


def _module(rows):
    steps = []
    for row in rows:
        outcome = row["outcome"]
        steps.append(dict(gate=outcome.get("gate"), adopted=outcome["status"] == "simulated_adoption",
                          continued=outcome["status"] == "continue_previous"))
    literal = _literal(json.dumps(steps, separators=(",", ":")))
    names = ["ORProof.Dispatch."+n for n in ("admitted", "sound", "retain")]
    names += ["gateChecks", "traceSafety"]
    source = f"""import ORProof.Dispatch
open ORProof.Dispatch
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
def traceSteps : List Step := readSteps {literal}
theorem gateChecks : audit [] traceSteps = true := by decide +kernel
theorem traceSafety : AllSafe [] traceSteps := sound _ _ gateChecks
"""
    return source+"".join(f"run_cmd ORProof.audit `{n}\n" for n in names), names


def certify(report):
    module, names = _module(report["results"])
    version = kernel.build(kernel.ROOT)
    built = kernel.lake(kernel.ROOT, "build", "ORProof.Dispatch")
    if built.returncode:
        raise RuntimeError(built.stdout[-1400:])
    status, axioms, log = kernel.audited_module(kernel.ROOT, module, names)
    if status != "accepted":
        raise Diagnostic("E_KERNEL", "/dispatch", "audited synthetic admission trace", log[-1300:])
    sources = ["ORProof/Dispatch.lean", "ORProof/Audit.lean", "dispatch.py", "../core/decision.py",
               "../library/allocation/dispatch.py", "../library/allocation/model.py", "../library/flow.py"]
    proof = dict(scope="synthetic_admission_trace", toolchain=version, module=kernel.digest(module),
                 axioms=axioms, trusted=["host_clock_and_roles", "observed_prefix", "python_snapshot",
                                        "flow_certificate_checker", "gate_projection", "journal_storage"],
                 sources={k: kernel.digest((kernel.ROOT/k).read_text(encoding="utf8")) for k in sources})
    return dict(report, proof=proof, id=identity("dispatch.receipt.v1", [report, proof]))
