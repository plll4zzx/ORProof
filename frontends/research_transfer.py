"""Synthesize a guarded loop edit and reuse its Lean proof across scalar tasks."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys

from checks import freeze
from core.math import Diagnostic, fields, identity
from core.program import run
from core.revision import require
from core.synthesis.research import replay
from core.wire import MODULE, REPORT
from formal import family_graph as family, kernel
from frontends import compose_series, family_evidence, task
from frontends.program_text import parse

SCHEMA = "orproof.transfer-report.v1"
NAME = "ORProof.Auto.discoveredStep"
PERMISSIONS = ["change_program", "propose_lemma", "provide_proof"]


def sites(program):
    """Find a unit induction variable whose loop guard supplies an invariant bound."""
    for pos, loop in enumerate(program["body"]):
        if loop[0] != "while" or not isinstance(loop[1], list) or loop[1][0] != "<":
            continue
        _, x, bound = loop[1]
        if (isinstance(x, str) and x != bound and ["<=", x, bound] in loop[2]
                and loop[4] == [["update", [[x, ["+", x, 1]]]]]):
            yield dict(position=pos, variable=x, bound=bound, invariant=["<=", x, bound],
                       guard=loop[1], update=loop[4][0][1][0][1])


def substitute(expr, env):
    if isinstance(expr, list):
        return [expr[0], *(substitute(arg, env) for arg in expr[1:])]
    return env.get(expr, expr)


def conjectures(site):
    # Replace the bound as a whole (it can depend on outer state). Only
    # operators from the matched AST and fresh symbols enter the proof text.
    x, bound = site["variable"], site["bound"]

    def abstract(term):
        if term == x:
            return "i"
        if term == bound:
            return "b"
        if isinstance(term, list):
            return [term[0], *(abstract(part) for part in term[1:])]
        return term

    old = [site["update"][0], "i", site["update"][2]]
    after = [old[0], old[1], "k"]
    preservation = substitute(abstract(site["invariant"]), {"i": after})
    conclusion = ["and", ["<", old, after], preservation]
    yield dict(rule="original_guard", guard=abstract(site["guard"]), conclusion=conclusion)

    # Solve the failed additive upper bound for available slack. Try the
    # excess over the old step first, strengthening the comparison on failure.
    comparison, (_, counter, width), limit = preservation
    gap = ["-", limit, counter]
    for demand in (["-", width, old[2]], width):
        for relation in (comparison, "<"):
            yield dict(rule="compare_slack", guard=[relation, demand, gap], conclusion=conclusion)


def lean(expr):
    if isinstance(expr, list):
        op, left, right = expr
        symbol = {"and": "∧", "<=": "≤", "<": "<", "+": "+", "-": "-"}[op]
        return f"({lean(left)} {symbol} {lean(right)})"
    require(expr in ("i", "b", "k", 1), "E_SCOPE", "/lemma", "abstract variable or unit", expr)
    return str(expr)


def declaration(claim):
    return (f"theorem discoveredStep (i b k : Int) (wide : 1 < k) (guard : {lean(claim['guard'])}) :\n"
            f"    {lean(claim['conclusion'])} := by omega\n"
            f"run_cmd ORProof.audit `{NAME}\n")


def propose(site, spend, attempts):
    for claim in conjectures(site):
        if not spend():
            return None
        code = declaration(claim)
        source = "import ORProof.Audit\nnamespace ORProof.Auto\n" + code + "end ORProof.Auto\n"
        status, axioms, log = kernel.audited_module(kernel.ROOT, source, [NAME])
        attempt = dict(claim=claim, source=source, status=status, axioms=axioms, log=log,
                       id=kernel.digest(source), origin="agent", dependencies=[],
                       feedback=attempts[-1]["id"] if attempts else None)
        attempts.append(attempt)
        if status == "accepted":
            return attempt
        if status != "open":
            break
    return None


def rewrite(program, site, guard, width):
    result = deepcopy(program)
    loop = result["body"][site["position"]]
    x = site["variable"]
    env = dict(i=x, b=site["bound"], k=width)
    check = substitute(guard, env)
    fast = ["update", [[x, ["+", x, width]]]]
    loop[4] = [["if", check, [fast], loop[4]]]
    return result, env


def prove(manifest, documents, current, claim, version):
    # Supply a proof fragment only. The frozen compiler and family auditor generate
    # the statement and check the actual instruction stream and dependency closure.
    profile, _, _ = compose_series.select(current)
    bundle = family._bundle(profile)
    entry = bundle[2][-1]
    require(entry.count("theorem sourceOptimal") == 1 and profile["namespace"] == "ORProof.Auto",
            "E_CAPABILITY", "/proof", "scalar optimal loop", profile["namespace"])
    tactic = """
theorem stepUpper (i b k : Int) (wide : 1 < k) (guard : GUARD) : i + k ≤ b :=
  (discoveredStep i b k wide guard).2
run_cmd ORProof.audit `ORProof.Auto.stepUpper
local macro_rules
  | `(tactic| scalar_arith) => `(tactic| (
    simp [binary,bit,Int.ofNat_eq_coe] at * <;>
      first | (apply stepUpper <;> omega) | omega))
""".replace("GUARD", lean(claim["guard"]))
    profile["declarations"].extend([NAME, "ORProof.Auto.stepUpper"])
    fragment = declaration(claim) + tactic
    bundle[2][-1] = entry.replace("theorem sourceOptimal", fragment + "theorem sourceOptimal")
    report = task.execute(None, manifest, [], prove=True, cold=True, documents=documents)
    graph = family.graph(bundle, current, report["execution"], report["proof"], version, details=True)
    return dict(fragment=fragment, graph=graph, execution=report["execution"], proof=report["proof"])


def compile_seed(goal, ref):
    manifest = deepcopy(goal)
    manifest["imports"]["program"] = ref
    current, docs = family_evidence.snapshot(manifest, [])
    require(current.analysis.guarantee.kind == "optimal", "E_SCOPE", "/goal", "optimal", "other")
    return manifest, docs, current, parse(docs["program"])[0]


def candidate(manifest, docs, program):
    text = MODULE.encode(program, "/program").decode()
    digest = kernel.digest(text)
    edited = deepcopy(manifest)
    edited["imports"]["program"] = dict(path=f"generated/{digest}.json", sha256=digest)
    documents = dict(docs, program=text)
    current = task.compile_task(None, edited, documents=documents)
    execution = run(current.revision.program, current.analysis, current.instance)
    return edited, documents, current, execution


def research(request, baseline, *, withdraw=None):
    fields(request, "/", ("schema", "goals", "library", "budget", "allow", "hints"))
    goals, library, budget = request["goals"], request["library"], request["budget"]
    require(request["schema"] == "orproof.transfer.v1" and type(goals) is list and 1 <= len(goals) <= 8
            and type(library) is list and 1 <= len(library) <= 8 and type(request["hints"]) is list,
            "E_SCOPE", "/request", "1..8 goals and program sources", "invalid")
    require(type(budget) is int and 0 <= budget <= 256, "E_BUDGET", "/budget", "0..256", budget)
    require(type(request["allow"]) is list and all(type(a) is str for a in request["allow"])
            and sorted(request["allow"]) == sorted(PERMISSIONS), "E_AUTHORITY", "/allow", PERMISSIONS, request["allow"])
    for goal in goals:
        fields(goal, "/goal", ("schema", "imports", "editable", "units", "transforms"))
        fields(goal["imports"], "/imports", [role for role in task.ROLES if role != "program"])
    family_evidence.check_baseline(freeze.verify, baseline)
    result = dict(schema=SCHEMA, request=request, baseline=baseline, withdrawn=withdraw, spent=0,
                  conjectures=[], tasks=[], acceptance="open", publication="withheld")
    lemma = None
    version = None

    def spend():
        if result["spent"] >= budget:
            return False
        result["spent"] += 1
        return True

    for goal in goals:
        row = dict(goal=identity("research.goal", goal), retrieval=[], trials=[], status="no_match")
        result["tasks"].append(row)
        options = []
        for ref in library:
            if not spend():
                row["status"] = "budget"
                break
            record = dict(source=ref, origin="library")
            row["retrieval"].append(record)
            try:
                manifest, docs, current, program = compile_seed(goal, ref)
            except Diagnostic as exc:
                record.update(status="incompatible", diagnostic=exc.record())
                continue
            initial = run(current.revision.program, current.analysis, current.instance)
            matches = list(sites(program))
            record.update(task=current.task_ref, status=initial["status"], sites=matches,
                          counts=initial["counts"], output=initial.get("output"))
            if not matches or initial["status"] != "execution_checked":
                continue
            if result["spent"] >= budget:
                row["status"] = "budget"
                break
            if not result["conjectures"]:
                version = result["toolchain"] = kernel.build(kernel.ROOT)
                kernel.lake(kernel.ROOT, "build", *family.MODULES).check_returncode()
                result["origin"] = dict(task=current.task_ref, site=matches[0])
                lemma = propose(matches[0], spend, result["conjectures"])
            if not lemma:
                row["status"] = "budget" if result["spent"] == budget else "unproved"
                continue
            if withdraw is not None:
                require(withdraw == lemma["id"], "E_VERSION", "/withdraw", "discovered proof id", withdraw)
                row["status"] = "withdrawn"
                continue
            for site in matches:
                for width in range(2, 5):
                    if not spend():
                        row["status"] = "budget"
                        break
                    edit, env = rewrite(program, site, lemma["claim"]["guard"], width)
                    trial = dict(origin="agent", seed=current.task_ref, site=site, substitution=env,
                                 lemma=lemma["id"], program=edit)
                    row["trials"].append(trial)
                    try:
                        changed, inputs, revision, execution = candidate(manifest, docs, edit)
                    except Diagnostic as exc:
                        trial.update(status="rejected", diagnostic=exc.record())
                        continue
                    trial.update(task=revision.task_ref, status=execution["status"], counts=execution["counts"],
                                 output=execution.get("output"), diagnostic=execution.get("diagnostic"))
                    steps = execution["counts"]["steps"]
                    if execution["status"] == "execution_checked" and steps < initial["counts"]["steps"]:
                        options.append((steps, revision.task_ref, trial, changed, inputs, revision))
            if row["status"] != "budget":
                row["status"] = "no_sample_gain"
        for _, _, trial, manifest, inputs, revision in sorted(options, key=lambda item: item[:2]):
            if not spend():
                row["status"] = "budget"
                break
            try:
                proof = prove(manifest, inputs, revision, lemma["claim"], version)
            except Diagnostic as exc:
                trial["failure"] = exc.record()
                row["status"] = "unproved"
                continue
            trial["evidence"] = proof
            graph = proof["graph"]
            if graph["status"] == "proved" and NAME in graph["dependencies"][graph["theorem"]]:
                row.update(status="proved", selected=trial["task"], reason="fewer_sample_steps",
                           reused=trial["seed"] != result["origin"]["task"])
                break
            row["status"] = "unproved"
    require(withdraw is None or lemma is not None,
            "E_VERSION", "/withdraw", "discovered proof id", withdraw)
    family_evidence.check_baseline(freeze.verify, baseline)
    return result


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", type=Path)
    parser.add_argument("--baseline", required=True)
    parser.add_argument("--withdraw")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--save", type=Path)
    mode.add_argument("--replay", type=Path)
    parser.add_argument("--expect")
    args = parser.parse_args(argv)
    try:
        request = MODULE.load(args.request, "/request")
        require(bool(args.replay) == (args.expect is not None), "E_REPLAY", "/expect", "digest with replay", "missing")
        require(not args.save or not args.save.exists(), "E_SCOPE", "/save", "unused path", "exists")
        if args.replay:
            saved = REPORT.load(args.replay, "/report")
            require(identity(SCHEMA, saved) == args.expect, "E_REPLAY", "/report", "independent digest", "changed")
        result = research(request, args.baseline, withdraw=args.withdraw)
        if args.replay:
            replay(saved, result)
        if args.save:
            payload = REPORT.encode(result, "/report", newline=True)
            with args.save.open("xb") as stream:
                stream.write(payload)
        print(json.dumps(dict(digest=identity(SCHEMA, result), spent=result["spent"],
                              proofs=[(c["id"], c["status"]) for c in result["conjectures"]],
                              tasks=[r["status"] for r in result["tasks"]], replayed=bool(args.replay))))
        return 0 if all(row["status"] == "proved" for row in result["tasks"]) else 2
    except (Diagnostic, OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        print(json.dumps(exc.record() if isinstance(exc, Diagnostic) else dict(error=str(exc))), file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
