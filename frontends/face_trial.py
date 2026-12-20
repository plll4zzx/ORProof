"""A separately pinned extension of the original two-arm branch study."""
import argparse
import json
from pathlib import Path
from subprocess import TimeoutExpired
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from core.backends.discrete import observe_solves
from core.math import Diagnostic, fields, identity
from core.synthesis.branch_policy import require
from core.synthesis.branch_search import feedback
from core.synthesis.face import select
from formal import face, kernel
from frontends import branch_trial as baseline
from frontends.branch_trial import TrialHost, compare, pinned, same, save
from frontends.mps import read_file, registered

PLAN = "orproof.face-trial.v1"
REPORT = "orproof.face-report.v1"
ARM = "forced"


def register(parent, raw, recipe=None, *, replay=False):
    expected = baseline.register(raw, parent["proposal"], parent["policy"], recipe)
    if replay:
        expected["solver"] = parent["solver"]
    same(parent, expected, "/parent")
    names = ("core/synthesis/face.py", "formal/face.py", "formal/ORProof/Face.lean",
             "frontends/face_trial.py")
    code = {n: kernel.digest((kernel.ROOT.parent/n).read_text(encoding="utf8")) for n in names}
    return dict(schema=PLAN, parent=parent, parent_pin=identity(baseline.PLAN, parent), code=code,
                arm=ARM, proposal=parent["proposal"], policy=parent["policy"],
                ranking="max_shortfall_then_repair_then_forced_distance", release="development_only")


def origins(target, proof):
    rows = [(i, j, r) for i, s in enumerate(target["scenarios"]) for j, r in enumerate(s["rows"])]
    names = []
    for atom in proof["atoms"]:
        tag, k = atom["source"]
        if tag == "row":
            i, j, row = rows[k]
            names.append(dict(name=row["rule"], source=f"/scenarios/{i}/rows/{j}"))
        else:
            names.append(dict(name=target["variables"][k]["name"], source=f"/variables/{k}/{tag}"))
    return names


class FaceHost(TrialHost):
    def __init__(self, plan, raw, recipe, state, expected=None):
        self._audited = {}
        self._audit_times = {}
        super().__init__(plan, raw, recipe, ARM, state, expected)
        self._restored = set(self._audited)

    def next(self, reply):
        model = feedback(reply)
        choice = select(model, self.rows)
        if choice is None or "equality" not in choice["reason"]:
            return choice
        reason = choice["reason"]
        path = choice["edit"]["path"]
        leaf = next(l for l in model["leaves"] if l["path"] == path)
        node = next(g["node"] for g in reply["obligations"] if g["path"] == path)
        proof = reason["equality"]
        binding = identity("face.origin.v1", [reply["task"], reply["head"], node, proof])
        # Only in-process reuse of a kernel check on this exact model revision.
        if binding not in self._audited:
            start = perf_counter_ns()
            self._audited[binding] = face.certify(model, leaf, proof)
            self._audit_times[binding] = perf_counter_ns()-start
        reason.update(binding=binding, kernel=self._audited[binding],
                      origins=origins(reply["result"]["target"], proof))
        return choice

    def measurements(self):
        return dict(super().measurements(), conditional_checks=[
            dict(binding=k, elapsed_ns=v, restored=k in self._restored) for k, v in self._audit_times.items()])


def run(plan, raw, recipe, state, *, steps=None, previous=None, recover=False):
    same(plan, register(plan["parent"], raw, recipe), "/registration")
    require(steps is None or type(steps) is int and steps > 0, "E_BUDGET", "/steps", "positive", steps)
    state = Path(state)
    prior = None
    if previous is not None:
        same(previous["pin"], identity(PLAN, plan), "/resume/pin")
        prior = previous["trace"]
    if prior or recover:
        require(state.is_file(), "E_SCOPE", "/state", "original database", "missing")
    else:
        # Exclusive creation prevents accidental reuse of a different study.
        state.touch(exist_ok=False)
    host = FaceHost(plan, raw, recipe, state, prior["final"]["checkpoint"] if prior else None)
    if prior:
        same(prior, host.trace(), "/resume/trace")
    for _ in range(steps or plan["policy"]["attempts"]):
        if not host.advance():
            break
    return dict(schema=REPORT, pin=identity(PLAN, plan), trace=host.trace(), observations=host.measurements())


def replay(plan, raw, recipe, report, *, reference=None):
    same(plan, register(plan["parent"], raw, recipe, replay=True), "/registration")
    fields(report, "/report", ("schema", "pin", "trace", "observations"))
    same([report["schema"], report["pin"]], [REPORT, identity(PLAN, plan)], "/scope")
    with TemporaryDirectory() as tmp, observe_solves() as calls:
        host = FaceHost(plan, raw, recipe, Path(tmp)/"fresh.sqlite")
        host.replay(report["trace"])
        same(calls, [], "/replay/backend")
    result = dict(status="replayed", solver_calls=0, observations="not_verified",
                  final=report["trace"]["final"], stop=report["trace"]["stop"])
    if reference is not None:
        baseline.replay(plan["parent"], raw, recipe, reference)
        result["against"] = {t["arm"]: compare([t, report["trace"]]) for t in reference["traces"]}
    return result


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="op", required=True)
    for op in ("register", "run", "replay"):
        p = actions.add_parser(op)
        source = p.add_mutually_exclusive_group(required=True)
        source.add_argument("--source", type=Path)
        source.add_argument("--p0033", type=Path)
        p.add_argument("--plan", type=Path)
        p.add_argument("--registration", type=Path, required=True)
        if op == "register":
            p.add_argument("--parent", type=Path, required=True)
            p.add_argument("--parent-pin", required=True)
        else:
            p.add_argument("--pin", required=True)
            p.add_argument("--report", type=Path, required=True)
            p.add_argument("--expect-report", required=op == "replay")
        if op == "run":
            p.add_argument("--state", type=Path, required=True)
            p.add_argument("--steps", type=int)
            mode = p.add_mutually_exclusive_group()
            mode.add_argument("--resume", type=Path)
            mode.add_argument("--recover", action="store_true")
        if op == "replay":
            p.add_argument("--reference", type=Path)
            p.add_argument("--reference-pin")
    args = parser.parse_args(argv)
    try:
        raw = registered(read_file(args.p0033))[0] if args.p0033 else read_file(args.source)
        recipe = read_file(args.plan) if args.plan else None
        if args.op == "register":
            parent = pinned(args.parent, args.parent_pin, baseline.PLAN)
            plan = register(parent, raw, recipe)
            save(args.registration, plan)
            result = dict(status="registered", pin=identity(PLAN, plan))
        else:
            plan = pinned(args.registration, args.pin, PLAN)
            if args.op == "run":
                require(not args.report.exists(), "E_SCOPE", "/report", "new output", "occupied")
                require(bool(args.resume) == bool(args.expect_report), "E_SCOPE", "/resume",
                        "report with external digest", "incomplete")
                old = pinned(args.resume, args.expect_report, REPORT) if args.resume else None
                report = run(plan, raw, recipe, args.state, steps=args.steps, previous=old, recover=args.recover)
                save(args.report, report)
                result = dict(status="recorded", digest=identity(REPORT, report),
                              final=report["trace"]["final"], stop=report["trace"]["stop"],
                              calls=report["observations"]["calls"])
            else:
                require(bool(args.reference) == bool(args.reference_pin), "E_SCOPE", "/reference",
                        "baseline report with external digest", "incomplete")
                old = pinned(args.reference, args.reference_pin, baseline.REPORT) if args.reference else None
                result = replay(plan, raw, recipe, pinned(args.report, args.expect_report, REPORT), reference=old)
    except Diagnostic as exc:
        print(json.dumps(dict(status="rejected", diagnostic=exc.record())))
        return 1
    except (TimeoutExpired, RuntimeError, OSError, ValueError, TypeError, IndexError, KeyError) as exc:
        print(json.dumps(dict(status="open", error=str(exc))))
        return 1
    print(json.dumps(result))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
