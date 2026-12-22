"""Certify scalar loop path coverage, step bounds and concrete interpreter executions."""
from checks import freeze
from core.agent_worker import bind
from core.analysis.path_execution import observe
from core.math import fields, identity
from core.program.draft import compile_draft
from core.revision import require
from core.wire import MODULE
from formal import kernel, path_execution
from formal.path_goals import Generator
from frontends import obligations, scope_proof, task
from frontends.program_text import parse

SCHEMA = "orproof.path-execution.v1"
ROLES = ("problem", "contract", "analysis", "data", "program")


def review(raw, submitted, baseline, *, saved=None, expected=None):
    manifest = MODULE.parse(raw, "/task")
    fields(manifest, "/task", ("schema", "imports"))
    require(manifest["schema"] == "orproof.path-study.v1", "E_SCHEMA", "/task", "path study", "invalid")
    refs = manifest["imports"]
    fields(refs, "/imports", ROLES)
    docs = {k: task.source(kernel.ROOT.parent, k, refs[k], original=True) for k in ROLES}
    inputs = dict(scope_proof.binding(raw, submitted, baseline),
                  imports={k: kernel.digest(text) for k, text in docs.items()})
    if expected is not None:
        require(type(saved) is dict and saved.get("schema") == SCHEMA and saved.get("binding") == inputs
                and identity(SCHEMA, saved) == expected, "E_EVIDENCE", "/report",
                "retained digest, sources and baseline", "mismatch")
    scope_proof.check_baseline(freeze.verify, baseline)
    sources = [docs.pop("program")]
    if submitted is not None:
        sources.append(submitted)
    spec = {k: MODULE.parse(text, "/imports/"+k) for k, text in docs.items()}
    require(type(spec["data"]) is list and 0 < len(spec["data"]) <= 32,
            "E_BUDGET", "/data", "1..32 inputs", "outside scope")
    study = obligations.review(spec, sources, audit=True)
    current = study["revisions"][-1]
    require(current["status"] == "proved", "E_PROOF", "/program", "closed path and selector goals",
            current.get("pending", current["status"]))
    analysis, cases = bind(spec)
    program = compile_draft(analysis.contract.problem, parse(sources[-1])[0])
    require(current["program"] == program.id and study["task"] == analysis.id,
            "E_EVIDENCE", "/program", "identical task and program", "mismatch")
    g = Generator(program, analysis)
    machine = path_execution.Machine(g.proc, g.head, analysis.contract.problem.params)
    rows = observe(program, analysis, cases, current["cases"], g.head, machine.width, machine.writes, study["limits"])
    proof = path_execution.certify(program, analysis, cases, rows)
    scope_proof.check_baseline(freeze.verify, baseline)
    result = dict(schema=SCHEMA, binding=inputs, study=study, cases=rows, proof=proof,
                  origin="submitted" if submitted is not None else "source",
                  acceptance="open", publication="withheld")
    digest = identity(SCHEMA, result)
    require(expected is None or digest == expected, "E_EVIDENCE", "/report",
            "identical reconstruction", "mismatch")
    return result, digest


def summarize(result):
    proof = result["proof"]
    cases = result["cases"]
    return dict(paths=[len(row["paths"]) for row in cases], max_steps=[row["max_steps"] for row in cases],
                preferred_steps=[row["preferred"][0]["steps"] for row in cases],
                max_writes=[row["max_writes"] for row in cases],
                preferred_writes=[row["preferred"][0]["writes"] for row in cases],
                steps_per_visit=proof["steps_per_visit"], runtime_refinement=proof["runtime_refinement"])


def main(argv=None):
    return scope_proof.main(__doc__, review, summarize, argv)


if __name__ == "__main__":
    raise SystemExit(main())
