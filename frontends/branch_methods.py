"""Run goal-directed method retrieval before each edit of a registered branch study."""
import argparse
import json
from pathlib import Path
from subprocess import TimeoutExpired
from tempfile import TemporaryDirectory

from core.backends.discrete import observe_solves
from core.math import Diagnostic, fields, identity
from core.method_runs import Dependencies
from core.synthesis import branch_methods as methods
from core.synthesis.branch_policy import require
from core.synthesis.branch_search import feedback
from formal import kernel
from frontends import branch_trial as baseline, face_trial
from frontends.branch_trial import compare, pinned, same, save
from frontends.face_link import LinkedHost
from frontends.mps import read_file, record, registered

SCHEMA = "orproof.branch-methods.v1"


class ResearchHost(LinkedHost):
    """Use the same proposal gate for live advance() and cold replay()."""

    def __init__(self, *args, **kwargs):
        self.index = methods.catalog()
        self.graph = Dependencies(self.index)
        self.decisions = {}
        super().__init__(*args, **kwargs)

    def next(self, reply):
        planned, run = methods.propose(self.index, feedback(reply), self.rows)
        # An archived choice is never used as a hint. Independently re-create
        # the old policy, check the Lean module, then require exact agreement.
        choice = super().next(reply)
        if choice is None:
            same(planned, None, "/proposal")
            return None
        reason = choice["reason"]
        plain = {k: v for k, v in reason.items() if k not in ("binding", "origins", "kernel")}
        same(planned, dict(choice, reason=plain), "/proposal")
        step = len(self.rows)
        if run["proposal"] is not None:
            selection = identity("face.selection", [reason["binding"], choice["edit"]])
            link = self.links[selection]
            run["instance"] = self._attach(reply, run["proposal"], link, reason, step)
        run.update(ordinal=step, remaining=reply["remaining"], rule=reason["rule"])
        same(self.decisions.setdefault(step, run), run, "/repeated_decision")
        return choice

    def _attach(self, reply, proposal, link, reason, step):
        path = proposal["edit"]["path"]
        column = proposal["edit"]["column"]
        revision = methods.theorem_binding(self.index, proposal)
        same([link["branch"], link["path"], link["binding"], link["edit"]],
             [reply["head"], path, reason["binding"], proposal["edit"]], "/instance")
        fixed = next(c for c in link["coordinates"] if c["column"] == column)
        same(fixed["value"], proposal["fraction"], "/fraction")
        names = [methods.THEOREM, "linked"+str(column), "splitLegal", "excludeIntegerContact"]
        require(all(n in link["axioms"] for n in names), "E_EVIDENCE", "/axioms", names, "missing")

        target = reply["result"]["target"]
        task = reply["task"]
        node = next(o for o in reply["obligations"] if o["path"] == path)
        # All task rows participate in feasibility, even those with zero price.
        deps = [self.graph.source("row/"+task+f"/{i}/{j}", "row", r)
                for i, s in enumerate(target["scenarios"]) for j, r in enumerate(s["rows"])]
        deps.append(self.graph.source("model/"+task, "model", {k: v for k, v in target.items()
                                                              if k != "scenarios"}))
        key = task+"/"+(path or "root")+"/"+node["node"]
        price = self.graph.source("price/"+key, "price", link["price"])
        branch = self.graph.source("branch/"+reply["head"], "branch", reply["head"])
        proof = self.graph.add("proof/"+link["id"], "proof", link["module"],
                               [methods.RULE, branch, price, *deps])
        context = dict(task=task, revision=reply["head"], path=path, node=node["node"],
                       goal=reply["goal"], local=node["missing"], origins=reason["origins"],
                       ordinal=step, price=price, lemma_revision=revision, link=link["id"],
                       module=link["module"], declarations=names, binding=link["binding"])
        instance = identity("research.branch.instance", [context, proposal])
        ref = self.graph.add("use/"+instance, "instance", instance, [methods.METHOD, proof])
        for goal in proposal["subgoals"]:
            self.graph.add(ref+"/"+goal["path"], "subgoal", identity("research.child", goal), [ref])
        return dict(context, ref=ref, verified="integer_contact_excluded")


def outcomes(trace, observations):
    """Count every attempt. Telemetry is observational and cannot qualify an arm."""
    rows = trace["history"]
    meters = observations["attempts"]
    require(type(meters) is list and len(meters) == len(rows), "E_EVIDENCE", "/attempts",
            "one observation slot per attempt", "different")
    attempts = []
    for row, meter in zip(rows, meters):
        evidence = row["evidence"]
        attempts.append(dict(action=row["choice"]["reason"]["rule"], proof_gain=row["improvement"],
                             finished=evidence is not None,
                             fallback=[] if evidence is None else [k for k, v in evidence.items() if v is None],
                             observation=meter))
    return dict(arm=trace["arm"], stop=trace["stop"], counted=len(rows), attempts=attempts,
                met=trace["checked"] and trace["final"]["met"], checked=trace["checked"],
                proof_bound=trace["final"]["bound"], shortfall=trace["final"]["shortfall"],
                feasible_gain=None, calls=observations["calls"], lean_ns=observations["lean_ns"],
                missing=sum(m is None for m in meters))


def study(plan, raw, recipe, report, reference, *, changes=None, previous=None):
    same(plan, face_trial.register(plan["parent"], raw, recipe, replay=True), "/registration")
    fields(report, "/report", ("schema", "pin", "trace", "observations"))
    same([report["schema"], report["pin"]], [face_trial.REPORT, identity(face_trial.PLAN, plan)], "/scope")
    with TemporaryDirectory() as tmp, observe_solves() as calls:
        host = ResearchHost(plan, raw, recipe, Path(tmp)/"research.sqlite")
        host.replay(report["trace"])
        baseline.replay(plan["parent"], raw, recipe, reference)
        same(calls, [], "/replay/backend")
    trace = report["trace"]
    arms = reference["traces"]
    meters = reference["observations"]
    require(type(meters) is list and len(meters) == len(arms), "E_EVIDENCE", "/reference",
            "both observation lists", "missing")
    against = {arm["arm"]: compare([arm, trace]) for arm in arms}
    results = [outcomes(t, m) for t, m in zip(arms, meters)]+[outcomes(trace, report["observations"])]
    sources = ("core/knowledge.py", "core/method_runs.py", "library/methods.json", "library/branch_methods.json",
               "core/synthesis/branch_methods.py", "core/synthesis/route_search.py", "frontends/branch_methods.py",
               "formal/ORProof/FaceLink.lean", "formal/face_link.py", "frontends/face_link.py")
    code = {s: kernel.digest((kernel.ROOT.parent/s).read_text(encoding="utf8")) for s in sources}
    evidence = dict(schema=SCHEMA, scope="development_replay", task=trace["task"], registration=report["pin"],
                    report=identity(face_trial.REPORT, report), reference=identity(baseline.REPORT, reference),
                    versions=code, budget=plan["policy"], solver_calls=0, observations="not_verified",
                    decisions=list(host.decisions.values()), links=list(host.links.values()),
                    dependencies=host.graph.snapshot(), arms=results, against=against,
                    attribution="proof_search_only", feasible_solution="fixed", generalization="not_tested")
    evidence["id"] = identity(SCHEMA, evidence)
    if previous is not None:
        same(previous, evidence, "/method/replay")
    if changes is None:
        changes = dict(withdrawn=[], replace={})
    return evidence, host.graph.impact(changes)


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    source = p.add_mutually_exclusive_group(required=True)
    source.add_argument("--source", type=Path)
    source.add_argument("--p0033", type=Path)
    p.add_argument("--plan", type=Path)
    for key in ("registration", "report", "reference"):
        p.add_argument("--"+key, required=True, type=Path)
    for key in ("pin", "expect-report", "reference-pin"):
        p.add_argument("--"+key, required=True)
    p.add_argument("--changes", type=Path)
    out = p.add_mutually_exclusive_group()
    out.add_argument("--save", type=Path)
    out.add_argument("--replay", type=Path)
    args = p.parse_args(argv)
    try:
        raw = registered(read_file(args.p0033))[0] if args.p0033 else read_file(args.source)
        recipe = read_file(args.plan) if args.plan else None
        evidence, impact = study(pinned(args.registration, args.pin, face_trial.PLAN), raw, recipe,
                                 pinned(args.report, args.expect_report, face_trial.REPORT),
                                 pinned(args.reference, args.reference_pin, baseline.REPORT),
                                 changes=record(args.changes), previous=record(args.replay))
        if args.save:
            save(args.save, evidence)
        print(json.dumps(dict(status="replayed", id=evidence["id"], solver_calls=evidence["solver_calls"],
                              proposals=[r["proposal"]["subgoals"] for r in evidence["decisions"] if r["proposal"]],
                              against=evidence["against"], impact=impact)))
    except Diagnostic as exc:
        print(json.dumps(dict(status="rejected", diagnostic=exc.record())))
        return 1
    except (TimeoutExpired, RuntimeError, OSError, ValueError, TypeError, IndexError, KeyError) as exc:
        print(json.dumps(dict(status="open", error=str(exc))))
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
