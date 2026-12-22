"""Recheck deterministic nested loops, calls and charges from each typed revision."""
from checks import freeze
from core.math import fields, identity
from core.revision import require
from core.wire import MODULE
from formal import changes, kernel, stack_machine
from frontends import scope_proof, task

SCHEMA = "orproof.stack-study.v1"


def inspect(current, data, engine, compare_cold):
    require(not current.projection and not current.analysis.computation.oracles, "E_CAPABILITY",
            "/task", "direct local program", "transform or external operation")
    stack_machine.Encode(current).model()
    row, effort = engine.observe(current, paths=1)
    require(row["coverage"] == "complete" and len(row["paths"]) == 1 and row["selected"] == 0,
            "E_COVERAGE", "/paths", "one complete deterministic execution", row["verdict"])
    if compare_cold:
        fresh, _ = changes.Study(cold=True).observe(current, paths=1)
        require(changes.same(fresh, row), "E_EVIDENCE", "/cold", "same complete revision", "different")
    leaf = changes.choice(row)
    decision = leaf["proof"]
    require(decision and decision["revision"] == current.id and decision["scope"] == "instance_decision"
            and decision["status"] == row["verdict"] and decision["point"] == leaf["execution"]["output"]["point"],
            "E_EVIDENCE", "/decision", "same decision in the original instance proof", "mismatch")
    proof = stack_machine.certify(current, data, leaf["execution"], decision["point"])
    return dict(review=row, work=effort, execution_proof=proof)


def review(raw, submitted, baseline, *, saved=None, expected=None):
    manifest = MODULE.parse(raw, "/task")
    require(type(manifest) is dict, "E_TYPE", "/task", "task object", "invalid")
    refs = manifest.get("imports")
    fields(refs, "/imports", task.ROLES)
    docs = {k: task.source(kernel.ROOT.parent, k, refs[k], original=True) for k in task.ROLES}
    inputs = dict(scope_proof.binding(raw, submitted, baseline),
                  imports={k: kernel.digest(text) for k, text in docs.items()})
    if expected is not None:
        require(type(saved) is dict and saved.get("schema") == SCHEMA and saved.get("binding") == inputs
                and identity(SCHEMA, saved) == expected, "E_EVIDENCE", "/report",
                "retained digest, task, original imports, changes and baseline", "mismatch")
    scope_proof.check_baseline(freeze.verify, baseline)
    edits = MODULE.parse(submitted, "/changes") if submitted is not None else []
    task.check_changes(edits)
    current = task.compile_task(None, manifest, documents=docs)
    engine = changes.Study(cold=not edits)
    rows = [inspect(current, docs["instance"], engine, bool(edits))]
    deltas = []
    for edit in edits:
        current = current.revise(edit)
        row = inspect(current, docs["instance"], engine, True)
        deltas.append(changes.compare(rows[-1]["review"], row["review"]))
        rows.append(row)
    scope_proof.check_baseline(freeze.verify, baseline)
    result = dict(schema=SCHEMA, binding=inputs, revisions=rows, changes=edits, comparisons=deltas,
                  origin="submitted" if submitted is not None else "source",
                  acceptance="open", publication="withheld")
    digest = identity(SCHEMA, result)
    require(expected is None or digest == expected, "E_EVIDENCE", "/report",
            "identical cold reconstruction", "mismatch")
    return result, digest


def summarize(result):
    rows = []
    for r in result["revisions"]:
        leaf = changes.choice(r["review"])
        decision, execution = leaf["proof"], leaf["execution"]
        rows.append(dict(exit=decision["status"], objective=decision["objective"], optimum=decision["optimum"],
                         calls=execution["cost"]["calls"], peak_frames=execution["cost"]["peak_frames"],
                         counts=execution["counts"]))
    return dict(execution="verified_typed_instance", revisions=rows, runtime_refinement="open")


def main(argv=None):
    return scope_proof.main(__doc__, review, summarize, argv)


if __name__ == "__main__":
    raise SystemExit(main())
