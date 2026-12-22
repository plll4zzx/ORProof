"""Recheck complete paths, nested loops, calls and charges from each typed revision."""
from checks import freeze
from core.math import fields, identity
from core.revision import require
from core.wire import MODULE
from formal import changes, kernel, stack_machine, stack_paths
from frontends import scope_proof, task

SCHEMA = "orproof.stack-study.v2"


def inspect(current, docs, engine, compare_cold):
    require(not current.projection and not current.analysis.computation.oracles, "E_CAPABILITY",
            "/task", "direct local program", "transform or external operation")
    data = docs["instance"]
    branching = any(b.op == "choose" for p in current.revision.program.procedures for b in p.blocks)
    backend = stack_paths if branching else stack_machine
    backend.Encode(current).model()
    limit = stack_paths.MAX_PATHS if branching else 1
    row, effort = engine.observe(current, paths=limit)
    require(row["coverage"] == "complete", "E_COVERAGE", "/paths",
            "every path returned a decision", row["verdict"])
    if compare_cold:
        fresh, _ = changes.Study(cold=True).observe(current, paths=limit)
        require(changes.same(fresh, row), "E_EVIDENCE", "/cold", "same complete revision", "different")
    if branching:
        proof = stack_paths.certify(current, data, docs["contract"], row)
        return dict(review=row, work=effort, execution_proof=proof)
    require(len(row["paths"]) == 1 and row["selected"] == 0, "E_COVERAGE", "/paths",
            "one deterministic execution", row["verdict"])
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
    rows = [inspect(current, docs, engine, bool(edits))]
    deltas = []
    for edit in edits:
        current = current.revise(edit)
        row = inspect(current, docs, engine, True)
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
        review = r["review"]
        rows.append(dict(exit=review["verdict"], selected_exit=decision["status"],
                         actions=review["actions"], paths=len(review["paths"]), selected=review["selected"],
                         max_steps=r["execution_proof"].get("max_steps", execution["counts"]["steps"]),
                         objective=decision["objective"], optimum=decision["optimum"],
                         calls=execution["cost"]["calls"], peak_frames=execution["cost"]["peak_frames"],
                         counts=execution["counts"]))
    return dict(execution="verified_typed_instance", revisions=rows, runtime_refinement="open")


def main(argv=None):
    return scope_proof.main(__doc__, review, summarize, argv)


if __name__ == "__main__":
    raise SystemExit(main())
