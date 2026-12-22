"""Compare a fixed delivery commitment with hypothetical capacity observations."""
from checks import freeze
from core.analysis.timing import compare, validate
from core.math import fields, identity
from core.revision import require
from core.wire import MODULE
from formal import kernel, timing
from frontends import scope_proof, task

SCHEMA = "orproof.capacity-timing.v1"


def review(raw, submitted, baseline, *, saved=None, expected=None):
    manifest = MODULE.parse(raw, "/task")
    require(type(manifest) is dict, "E_TYPE", "/task", "task object", "invalid")
    refs = manifest.get("imports")
    fields(refs, "/imports", task.ROLES)
    docs = {role: task.source(kernel.ROOT.parent, role, refs[role], original=True) for role in task.ROLES}
    inputs = dict(scope_proof.binding(raw, submitted, baseline),
                  imports={role: kernel.digest(text) for role, text in docs.items()})
    if expected is not None:
        require(type(saved) is dict and saved.get("schema") == SCHEMA and saved.get("binding") == inputs
                and identity(SCHEMA, saved) == expected, "E_EVIDENCE", "/report",
                "retained digest, original sources and baseline", "mismatch")
    scope_proof.check_baseline(freeze.verify, baseline)
    binding = task.compile_task(None, manifest, documents=docs).projection
    require(binding is not None, "E_CAPABILITY", "/transforms", "two-period allocation", "absent")
    stage = None
    if submitted is not None:
        policy = MODULE.parse(submitted, "/candidate")
        validate(binding, policy)
        stage = policy["stage"]
    summary = compare(binding)
    # Rebuild the original decision independently of both the policy and the saved report.
    run = task.execute(None, manifest, [], prove=True, cold=True, documents=docs)
    original = run["proof"]["original"]
    outcome = run["execution"]["projection"]
    status = "common_witness" if summary["common"] else "no_common_decision"
    require(original["quantifier"] == "exists_fixed_forall"
            and original["decision"] == outcome["decision"]
            and original["conclusion"] == outcome["status"] == status
            and outcome["common"] == summary["common"]
            and outcome["individual"] == binding.summary["by_scenario"],
            "E_EVIDENCE", "/execution", "unchanged prior commitment", "mismatch")
    proof = timing.certify(binding, summary, submitted)
    require(original["binding"] == binding.id and
            all(proof[key] == original[key] for key in ("allocation", "manifest", "binding")),
            "E_EVIDENCE", "/proof", "same original inputs", "mismatch")
    scope_proof.check_baseline(freeze.verify, baseline)
    result = dict(schema=SCHEMA, binding=inputs, run=run, timing=summary, proof=proof,
                  actual_stage=0, comparison="hypothetical_capacity_prefix", candidate_stage=stage,
                  origin="submitted" if submitted is not None else "synthesized",
                  acceptance="open", publication="withheld")
    digest = identity(SCHEMA, result)
    require(expected is None or digest == expected, "E_EVIDENCE", "/report",
            "identical reconstruction", "mismatch")
    return result, digest


def summarize(result):
    summary = result["timing"]
    return dict(actual=result["run"]["execution"]["projection"]["status"],
                common=summary["common"], earliest=summary["earliest"],
                feasible=[p["feasible"] for p in summary["profiles"]],
                candidate_stage=result["candidate_stage"])


def main(argv=None):
    return scope_proof.main(__doc__, review, summarize, argv)


if __name__ == "__main__":
    raise SystemExit(main())
