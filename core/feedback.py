"""Bind concrete failures and resumable checks to the current host and revision."""
from core.math import identity
from core.synthesis.inspection import goals


def ticket(workspace, report):
    scope = dict(workspace=workspace, **{key: report[key] for key in
                 ("task", "program", "revision", "index", "mode", "limits")})
    return dict(schema="orproof.resume.v1", id=identity("resume.v1", scope), **scope)


def interrupted(report):
    if not report["pending"]:
        return False
    for run in (report, report.get("audit", {}).get("cold", {})):
        if run.get("resources", {}).get("interruption") in ("timeout", "memory_limit"):
            return True
        if run.get("proof", {}).get("reason") in ("budget", "backend_timeout"):
            return True
        for case in run.get("cases", ()):
            if case["frontier"] or case.get("witness", {}).get("diagnostic", {}).get("code") in (
                    "E_FUEL", "E_BUDGET"):
                return True
    return False


def compare_checks(checks, base, revision):
    """Compare the requested pair, which need not have been checked consecutively."""
    def latest(key):
        return next((c for c in reversed(checks) if c["revision"] == key), None)

    left, right = latest(base), latest(revision)
    if not left or not right:
        return dict(status="missing_check", missing=[k for k, r in ((base, left), (revision, right)) if not r])
    old, new = ({g["name"]: g["id"] for g in r["proof"]["goals"]} for r in (left, right))
    before, after = ({case["instance"]: case for case in r["cases"]} for r in (left, right))
    changes = []
    for key in sorted(before.keys() | after.keys()):
        a, b = before.get(key, {}), after.get(key, {})
        if a.get("digest") != b.get("digest"):
            changes.append(dict(instance=key, before=a.get("status"), after=b.get("status"),
                                original=a.get("default"), current=b.get("default")))
    return dict(status="compared", indices=[left["index"], right["index"]],
                conclusions=[left["status"], right["status"]], cases=changes,
                added=sorted(new.keys()-old.keys()), removed=sorted(old.keys()-new.keys()),
                rebound=sorted(k for k in new.keys() & old.keys() if new[k] != old[k]),
                reused_from=right["proof"].get("reused_from"))


def diagnostics(space, revision, report, writable, dependencies):
    targets = goals(space, revision)
    locations = space.locations(revision)
    issues = []
    for index, case in enumerate(report["cases"]):
        witness = case.get("witness")
        if not witness:
            continue
        detail = witness["diagnostic"]
        step = witness["step"] or {}
        code = detail.get("code", "E_EXIT")
        expected, actual = detail.get("expected"), detail.get("actual")
        source = witness["source"]
        kind, parent = None, None
        facts = dict(choices=witness.get("choices", []))
        status = "observed"
        if code == "E_RANK" and step.get("op") == "while":
            previous = expected[1]
            facts.update(rank_before=previous, rank_after=actual)
            if previous is not None and actual >= previous:
                code, kind = "E_DECREASE", "rank_decrease"
            else:
                kind = "rank_nonnegative"
            parent, status = "termination", "refuted"
        elif code == "E_NO_ACTION":
            kind, parent, status = "progress_or_fallback", "progress", "refuted"
        elif witness["status"] == "counterexample":
            # A bad output is about the exit contract, not every guarantee in it.
            kind, status = "exit_contract", "refuted"
            facts["exit"] = witness["exit"]
        elif witness["status"] in ("blocked", "unknown"):
            status = witness["status"]
        elif source and step.get("op") == "choose":
            block = next(p for p in revision.program.procedures if p.name == step["procedure"]).blocks[step["block"]]
            if source.startswith(block.path+"/4"):
                kind = "score_domain"
            elif source.startswith(block.path+"/3"):
                kind = "guard_domain"
        target = next((g for g in targets if g["kind"] == kind and g.get("procedure") == step.get("procedure")
                       and g.get("block") == step.get("block")), None)
        ref = dict(revision=revision.id, index=report["index"], case=index, digest=witness["digest"])
        goal = target["id"] if target else identity("execution-issue.v1", [ref, code])
        blocked = [g["id"] for g in targets if g["kind"] == parent]
        roots = {c["path"]+"/3" for c in facts["choices"]}
        editable = set(target.get("sites", ())) if target else set()
        for key, loc in locations.items():
            if any(p in roots or (source and (source == p or source.startswith(p+"/"))) for p in loc["roots"]):
                editable.add(key)
        issues.append(dict(schema="orproof.diagnostic.v1", task=space.task.id, revision=revision.id,
                           scope="single_execution", goal=goal, kind=kind, code=code, status=status,
                           source=source, facts=facts, expected=expected, actual=actual, blocked=blocked,
                           editable=sorted(editable.intersection(writable)), dependencies=dependencies,
                           replay=ref, witness=dict(kind="reachable", inputs=witness["input"],
                                                    actions=witness["actions"])))
    return issues


def trust_manifest(report, task, dependencies, interpreter):
    proof = report["proof"]
    backend = proof.get("receipt", {}).get("backend", {})
    problem = task.contract.problem
    return dict(schema="orproof.check-trust.v1", dependencies=dependencies, problem=problem.id,
                assumptions=[t.id for t in problem.assumptions], interpreter=interpreter,
                rule=proof.get("dependencies", {}).get("rule"), backend=task.trust,
                toolchain=backend.get("environment"), axioms=backend.get("axioms", {}),
                translation=proof.get("translation"), implementation_refinement="open",
                kernel_calls=proof["calls"], reused_from=proof.get("reused_from"),
                cold_audit=report.get("audit", {}).get("status"), seed=None,
                enumeration="ascending_depth_first", actions=report["actions"],
                inputs=[c["instance"] for c in report["cases"]])
