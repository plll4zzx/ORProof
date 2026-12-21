"""A separately registered branch study. Try strict contact exclusion before splitting."""
import argparse
import json
from pathlib import Path
from subprocess import TimeoutExpired
from tempfile import TemporaryDirectory

from core.backends.discrete import observe_solves
from core.math import Diagnostic, fields, identity
from core.synthesis.branch_policy import require
from formal import kernel, strict_bound
from frontends import face_trial
from frontends.branch_methods import ResearchHost
from frontends.branch_trial import pinned, same, save
from frontends.mps import read_file, registered

PLAN = "orproof.strict-trial.v1"
REPORT = "orproof.strict-report.v1"
SOURCES = ("core/knowledge.py", "core/method_runs.py", "library/methods.json", "library/branch_methods.json",
           "core/synthesis/branch_methods.py", "core/synthesis/route_search.py", "frontends/branch_methods.py", "formal/ORProof/FaceLink.lean",
           "formal/face_link.py", "frontends/face_link.py", "formal/ORProof/StrictBound.lean",
           "core/synthesis/strict_bound.py", "formal/strict_bound.py", "frontends/strict_bound.py")


def register(parent, raw, recipe=None, *, replay=False):
    same(parent, face_trial.register(parent["parent"], raw, recipe, replay=replay), "/parent")
    code = {s: kernel.digest((kernel.ROOT.parent/s).read_text(encoding="utf8")) for s in SOURCES}
    return dict(schema=PLAN, parent=parent, parent_pin=identity(face_trial.PLAN, parent), code=code,
                proposal=parent["proposal"], policy=parent["policy"], release="development_only",
                strategy="strict_before_forced_split", stop="check_on_original_goal")


def best(trace, proofs, goal):
    # Compare independent root bounds in original units. Never add improvements.
    final = trace["final"]
    sign = 1 if goal["kind"] == "lower" else -1
    bound, gap, witness = final["bound"], final["gap"], None
    for proof in proofs:
        r = proof["result"]
        if sign*(r["original"]["value"]-bound["value"]) > 0:
            bound, gap, witness = r["original"], r["gap"], proof["id"]
    shortfall = max(0, sign*(goal["value"]-bound["value"]))
    return dict(bound=bound, gap=gap, witness=witness, shortfall=shortfall,
                met=trace["checked"] and shortfall == 0, optimal=trace["checked"] and gap == 0)


class StrictHost(ResearchHost):
    def __init__(self, *args, **kwargs):
        self.proofs, self.costs = {}, {}
        super().__init__(*args, **kwargs)
        self.restored = set(self.proofs)

    def next(self, reply):
        choice = super().next(reply)
        if not choice or "equality" not in choice["reason"]:
            return choice
        key = identity("face.selection", [choice["reason"]["binding"], choice["edit"]])
        link = self.links[key]
        if key not in self.proofs:
            proof, meter = strict_bound.certify(self._raw, self._recipe, self._state.current, choice, reply, link)
            self.proofs[key], self.costs[key] = proof, meter
        proof = self.proofs[key]
        if proof["result"]["met"]:
            # The actual charged action is a cold check. Keep the superseded
            # proposal in the record, but do not mutate the tree or pay for a cut.
            return dict(op="check", reason=dict(rule="strict_met", proof=proof["id"], proposed=choice))
        return choice

    def trace(self):
        row = super().trace()
        proofs = list(self.proofs.values())
        return dict(row, arm="strict", links=list(self.links.values()), proofs=proofs,
                    conclusion=best(row, proofs, self._policy["request"]["goal"]))

    def measurements(self):
        return dict(super().measurements(), strict_checks=[
            dict(self.costs[key], proof=p["id"], restored=key in self.restored)
            for key, p in self.proofs.items()])


def run(plan, raw, recipe, state, *, steps=None, previous=None):
    same(plan, register(plan["parent"], raw, recipe), "/registration")
    require(steps is None or type(steps) is int and steps > 0, "E_BUDGET", "/steps", "positive", steps)
    pin = identity(PLAN, plan)
    expected = None
    if previous is None:
        state.touch(exist_ok=False)
    else:
        same([previous["schema"], previous["pin"]], [REPORT, pin], "/resume")
        require(state.is_file(), "E_SCOPE", "/state", "original journal", "missing")
        expected = previous["trace"]["final"]["checkpoint"]
    host = StrictHost(plan, raw, recipe, state, expected)
    if previous is not None:
        same(host.trace(), previous["trace"], "/resume/trace")
    for _ in range(steps or plan["policy"]["attempts"]):
        if not host.advance():
            break
    return dict(schema=REPORT, pin=pin, trace=host.trace(), observations=host.measurements())


def metrics(report):
    trace, obs = report["trace"], report["observations"]
    history = trace["history"]
    meters = obs["attempts"]
    require(type(meters) is list and len(meters) == len(history), "E_EVIDENCE", "/attempts",
            "one slot per attempt", "mismatch")
    calls = sum(b["calls"] for m in meters if m for b in m["backend"])
    missing = sum(m is None for m in meters)
    same([obs["calls"], obs["missing"]], [calls, missing], "/observations")
    result = dict(attempts=len(history), splits=sum(r["choice"].get("edit", {}).get("kind") == "split"
                                                   for r in history), stop=trace["stop"],
                  unfinished=sum(r["evidence"] is None for r in history),
                  observed_calls=None if missing else calls, missing=missing)
    if trace["arm"] == "strict":
        checks = obs["strict_checks"]
        same([c["proof"] for c in checks], [p["id"] for p in trace["proofs"]], "/strict_checks")
        result.update(strict_ns=sum(c["total_ns"] for c in checks if not c["restored"]),
                      restored_strict_ns=sum(c["total_ns"] for c in checks if c["restored"]))
    return result


def replay(plan, raw, recipe, report, *, reference=None):
    same(plan, register(plan["parent"], raw, recipe, replay=True), "/registration")
    fields(report, "/report", ("schema", "pin", "trace", "observations"))
    same([report["schema"], report["pin"]], [REPORT, identity(PLAN, plan)], "/scope")
    trace = report["trace"]
    with TemporaryDirectory() as tmp, observe_solves() as calls:
        host = StrictHost(plan, raw, recipe, Path(tmp)/"strict.sqlite")
        host.replay(trace)
        same(calls, [], "/replay/backend")
    result = dict(status="replayed", solver_calls=0, observations="not_verified",
                  conclusion=trace["conclusion"], strict=metrics(report))
    if reference is not None:
        face_trial.replay(plan["parent"], raw, recipe, reference)
        old = reference["trace"]
        for key in ("task", "initial"):
            same(trace[key], old[key], "/comparison/"+key)
        result["forced"] = metrics(reference)
        comparison = dict(status="incomplete")
        if trace["checked"] and old["checked"]:
            new = trace["conclusion"]
            sign = 1 if new["bound"]["kind"] == "lower" else -1
            a, b = result["forced"], result["strict"]
            delta = None if a["missing"] or b["missing"] else a["observed_calls"]-b["observed_calls"]
            comparison = dict(status="checked", met=[old["final"]["met"], new["met"]],
                              original_gain=sign*(new["bound"]["value"]-old["final"]["bound"]["value"]),
                              fewer_splits=a["splits"]-b["splits"], observed_calls_saved=delta)
        result["against"] = comparison
    return result


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    subs = p.add_subparsers(dest="op", required=True)
    for op in ("register", "run", "replay"):
        a = subs.add_parser(op)
        source = a.add_mutually_exclusive_group(required=True)
        source.add_argument("--source", type=Path)
        source.add_argument("--p0033", type=Path)
        a.add_argument("--plan", type=Path)
        a.add_argument("--registration", type=Path, required=True)
        if op == "register":
            a.add_argument("--parent", required=True, type=Path)
            a.add_argument("--parent-pin", required=True)
        else:
            a.add_argument("--pin", required=True)
            a.add_argument("--report", type=Path, required=True)
            a.add_argument("--expect-report", required=op == "replay")
        if op == "run":
            a.add_argument("--state", type=Path, required=True)
            a.add_argument("--steps", type=int)
            a.add_argument("--resume", type=Path)
        if op == "replay":
            a.add_argument("--reference", type=Path)
            a.add_argument("--reference-pin")
    args = p.parse_args(argv)
    try:
        raw = registered(read_file(args.p0033))[0] if args.p0033 else read_file(args.source)
        recipe = read_file(args.plan) if args.plan else None
        if args.op == "register":
            plan = register(pinned(args.parent, args.parent_pin, face_trial.PLAN), raw, recipe)
            save(args.registration, plan)
            result = dict(status="registered", pin=identity(PLAN, plan))
        else:
            plan = pinned(args.registration, args.pin, PLAN)
            if args.op == "run":
                require(not args.report.exists(), "E_SCOPE", "/report", "new output", "occupied")
                require(bool(args.resume) == bool(args.expect_report), "E_SCOPE", "/resume", "path and pin", "partial")
                prev = pinned(args.resume, args.expect_report, REPORT) if args.resume else None
                new = run(plan, raw, recipe, args.state, steps=args.steps, previous=prev)
                save(args.report, new)
                result = dict(status="recorded", digest=identity(REPORT, new), conclusion=new["trace"]["conclusion"],
                              strict=metrics(new))
            else:
                require(bool(args.reference) == bool(args.reference_pin), "E_SCOPE", "/reference",
                        "path and pin", "partial")
                ref = pinned(args.reference, args.reference_pin, face_trial.REPORT) if args.reference else None
                result = replay(plan, raw, recipe, pinned(args.report, args.expect_report, REPORT), reference=ref)
    except Diagnostic as exc:
        print(json.dumps(dict(status="rejected", diagnostic=exc.record())))
        return 1
    except (RuntimeError, TimeoutExpired, OSError, ValueError, TypeError, KeyError, IndexError) as exc:
        print(json.dumps(dict(status="open", error=str(exc))))
        return 1
    print(json.dumps(result))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
