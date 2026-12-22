"""Prove total all-action families and compare each supplied input to the stack semantics."""
from checks import freeze
from core.agent_worker import bind
from core.math import Vector, fields, identity
from core.program import explore, lower, replay, run
from core.revision import require
from core.wire import MODULE
from formal import family_cost, family_parts, kernel, stack_paths, vector_fold
from frontends import scope_proof, task
from frontends.program_text import parse

SCHEMA = "orproof.family-cost.v1"
ROLES = ("problem", "contract", "analysis", "data", "program")


def observe(program, analysis, case):
    args = program, analysis, case
    tree = explore(*args, paths=stack_paths.MAX_PATHS)
    require(tree["coverage"] == "complete" and not tree["frontier"] and
            tree["status"] == "instance_checked" and tree["executions"],
            "E_COVERAGE", "/cases", "every branch completed with a valid solution", tree["status"])
    runs = tree["executions"]
    selected = run(*args)
    for e in runs:
        replay(*args, e)
        require(e["status"] == "execution_checked" and e["program"] == program.id and
                e["subject"] == program.bind(analysis).id and e["instance"] == case.id,
                "E_EVIDENCE", "/trace", "execution on this input and program", e["status"])
    require(runs.count(selected) == 1, "E_EVIDENCE", "/default", "one default path", "mismatch")
    enc = stack_paths.Encode.from_program(program,case)
    bundle = enc.bundle(runs, runs.index(selected))
    record = dict(instance=case.id, execution=identity("exploration", tree), selected=bundle["selected"],
                  paths=[dict(actions=e["actions"], point=e["output"]["point"], steps=e["counts"]["steps"],
                              trace=identity("execution",e)) for e in runs])
    return record, enc, bundle


def prove(program, analysis, cases, raw_cases, contract, *, comparison=None, session=None):
    vector = any(isinstance(d.kind,Vector) for d in analysis.contract.problem.decisions)
    require(vector or comparison is None, "E_SCOPE", "/comparison", "vector family", "scalar")
    g = (vector_fold.Generator(program, analysis, comparison=comparison) if vector
         else family_cost.Generator(program, analysis))
    require(0 < len(cases) == len(raw_cases), "E_COVERAGE", "/data", "every regression input", "mismatch")
    results, trials = [], []
    for case, data in zip(cases, raw_cases):
        row, enc, bundle = observe(program, analysis, case)
        raw = MODULE.encode(data, "/case").decode()
        trials.append((case,enc,raw,contract,bundle))
        results.append(row)
    require(session is None or type(session) is family_parts.Session,
            "E_SCOPE", "/session", "local proof session", "invalid")
    parts = None if session is None else family_parts.Partition()
    code, names, potentials = g.generate(trials=trials, parts=parts)
    version = kernel.build(kernel.ROOT)
    semantics = "ORProof.StackRefinement" if vector else "ORProof.FamilyCost"
    build = kernel.lake(kernel.ROOT, "build", semantics, "ORProof.StackPaths", "ORProof.Expected")
    require(build.returncode == 0, "E_KERNEL", "/build", "compiled cost semantics", "failed")
    if session is None:
        status, axioms, _ = kernel.audited_module(kernel.ROOT, code, names)
    else:
        status, axioms = session.audit(parts, code, names, analysis.id, version)
    require(status == "accepted", "E_PROOF", "/family", "totality, contract and step bound", status)
    for row,case in zip(results,cases):
        entry = potentials[0]
        values = dict(case.parameters)
        bound = entry["constant"] + sum(w*values[k] for k,w in entry["inputs"].items())
        require(all(0 < r["steps"] <= bound for r in row["paths"]), "E_EVIDENCE",
                "/steps", "positive and within proved bound", "mismatch")
        row["bound"] = bound
    report = dict(module=kernel.digest(code), toolchain=version, axioms=axioms, potentials=potentials,
                cases=results, task=analysis.id, contract=analysis.contract.id, program=program.id,
                subject=program.bind(analysis).id, actions="all",
                scope="lifted_vector_fold" if vector else "lifted_scalar_family",
                total="proved", feasible="proved", step_bound="proved", runtime_refinement="open",
                optimal="proved" if analysis.guarantee.kind=="optimal" else "unclaimed",
                translation="trusted_typed_cfg_and_lifting", bit_complexity="open")
    if vector:
        report["stack_family"] = dict(status="proved",inputs="all_valid",actions="all",
            semantics="StackPaths.Walk",termination="closed",equivalence="answers_and_event_lengths")
        report["translation"] = "trusted_source_to_typed_cfg_and_contract_expressions"
        report["direct_execution"] = "same_decisions_and_steps"
    if vector and g.comparison:
        report["comparison"] = dict(g.comparison.summary, status="proved")
    return report


def review(raw, submitted, baseline, *, saved=None, expected=None, session=None):
    manifest = MODULE.parse(raw, "/task")
    fields(manifest, "/task", ("schema","imports"))
    require(manifest["schema"] in ("orproof.path-study.v1","orproof.path-comparison.v1"),
            "E_SCHEMA", "/task", "path study", "invalid")
    refs = manifest["imports"]
    related = manifest["schema"] == "orproof.path-comparison.v1"
    roles = (*ROLES, "comparison") if related else ROLES
    fields(refs, "/imports", roles)
    docs = {k:task.source(kernel.ROOT.parent,k,refs[k],original=True) for k in roles}
    binding = dict(scope_proof.binding(raw,submitted,baseline),
                   imports={k:kernel.digest(v) for k,v in docs.items()})
    if expected is not None:
        require(type(saved) is dict and saved.get("schema") == SCHEMA and saved.get("binding") == binding
                and identity(SCHEMA,saved) == expected, "E_EVIDENCE", "/report",
                "original task, source, imports and retained digest", "mismatch")
    scope_proof.check_baseline(freeze.verify, baseline)
    source = docs["program"] if submitted is None else submitted
    spec = {k:MODULE.parse(docs[k],"/imports/"+k) for k in roles if k != "program"}
    require(type(spec["data"]) is list and 0 < len(spec["data"]) <= 32, "E_BUDGET", "/data",
            "1..32 inputs", "out of range")
    comparison = spec.pop("comparison", None)
    require(not related or type(comparison) is dict, "E_SCHEMA", "/comparison", "prefix data", "invalid")
    analysis, cases = bind(spec)
    program = lower(analysis.contract.problem, parse(source)[0])
    proof = prove(program, analysis, cases, spec["data"], docs["contract"],
                  comparison=comparison, session=session)
    scope_proof.check_baseline(freeze.verify, baseline)
    result = dict(schema=SCHEMA, binding=binding, proof=proof, origin="submitted" if submitted is not None
                  else "source", acceptance="open", publication="withheld")
    digest = identity(SCHEMA, result)
    require(expected is None or digest == expected, "E_EVIDENCE", "/report",
            "identical cold reconstruction", "mismatch")
    return result,digest


def summarize(result):
    proof = result["proof"]
    detail = {k:proof[k] for k in ("direct_execution","stack_family","comparison") if k in proof}
    return dict(**detail, scope=proof["scope"], entry=proof["potentials"][0],
                feasible=proof["feasible"], optimal=proof["optimal"],
                paths=[len(r["paths"]) for r in proof["cases"]],
                observed=[max(p["steps"] for p in r["paths"]) for r in proof["cases"]],
                bounds=[r["bound"] for r in proof["cases"]], runtime_refinement="open")


def main(argv=None):
    return scope_proof.main(__doc__,review,summarize,argv)


if __name__ == "__main__":
    raise SystemExit(main())
