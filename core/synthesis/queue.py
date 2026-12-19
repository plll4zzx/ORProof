"""Replay a FIFO search prefix from the host's inputs, never from saved verdicts."""
from copy import deepcopy

from core.math import Diagnostic, canonical, fields, identity
from core.program import explore, replay
from core.program.implementation import interpreter

SCHEMA = "orproof.candidate-queue.v1"
FRESH = object()


def screen(space, revision, instances, limits, previous=None):
    """A negative decision requires a concrete, independently replayable execution."""
    task, program = space.task, revision.program
    trials = []
    result = dict(status="screened", trials=trials, family="open", witness=None)
    for instance in instances:
        search = explore(program, task, instance, **limits)
        leaves = search["executions"]
        trials.append(dict(instance=instance.id, status=search["status"], coverage=search["coverage"],
                           frontier=search["frontier"], digest=identity("exploration", search),
                           paths=[dict(actions=x["actions"], status=x["status"], counts=x["counts"],
                                       objective=x.get("exit", {}).get("objective")) for x in leaves]))
        failed = next((x for x in leaves if x["status"] == "counterexample"), None)
        if failed is not None:
            trace = failed if previous is None else previous.get("witness")
            verified = replay(program, task, instance, trace, fuel=limits["fuel"], limit=limits["limit"])
            if identity("trace", verified) != identity("trace", failed):
                raise Diagnostic("E_EVIDENCE", "/witness", "first failing execution", "mismatch")
            return dict(result, status="refuted", witness=verified)
        if search["coverage"] != "complete" or any(x["status"] != "execution_checked" for x in leaves):
            result["status"] = "open"
    return result


class Queue:
    """The host supplies expansion and hint functions. Only screen can refute a program."""

    def __init__(self, space, instances, patches, *, expand, hint, points=(), paths=1000,
                 fuel=100000, limit=100000):
        self.space, self.instances = space, tuple(instances)
        self.expand, self.hint = expand, hint
        self.points, self.patches = deepcopy(list(points)), deepcopy(list(patches))
        self.limits = dict(paths=paths, fuel=fuel, limit=limit)
        for k, v in self.limits.items():
            if type(v) is not int or v <= 0:
                raise Diagnostic("E_BUDGET", "/"+k, "positive integer", v)
        if not self.instances or space.task.contract.actions != "all":
            raise Diagnostic("E_SCOPE", "/training", "nonempty inputs and all actions", "unsupported")
        data = []
        for x in self.instances:
            if x.problem.id != space.task.contract.problem.id:
                raise Diagnostic("E_SCOPE", "/training", space.task.contract.problem.id, x.problem.id)
            data.append(dict(id=x.id, input={k: canonical(v) for k, v in x.parameters}))
        self.scope = dict(space=space.inspect(), interpreter=interpreter()["id"], training=data,
                          patches=self.patches, points=self.points, limits=self.limits, order="fifo")

    def run(self, budget=0, saved=FRESH):
        if type(budget) is not int or budget < 0:
            raise Diagnostic("E_BUDGET", "/budget", "nonnegative additional candidates", budget)
        revisions, pending, records = {}, [], []

        def submit(revision, origin):
            if revision.id in revisions:
                raise Diagnostic("E_DUPLICATE", "/patch", "new revision", revision.id)
            revisions[revision.id] = revision
            pending.append(dict(revision=revision.record(), origin=origin))

        def snapshot():
            return dict(schema=SCHEMA, scope=deepcopy(self.scope), records=records, pending=pending,
                        spent=len(records), status="paused" if pending else "exhausted")

        def step(previous=None):
            entry = pending.pop(0)
            rev = revisions[entry["revision"]["id"]]
            outcome = screen(self.space, rev, self.instances, self.limits, previous)
            outcome["training"] = outcome.pop("trials")
            hints = [self.hint(rev, point) for point in self.points] if entry["origin"] != "seed" else []
            record = dict(entry, **outcome, hints=hints, expansion=None)
            if entry["origin"] == "agent":
                # A failed initial parameter can still yield a useful structural revision.
                prior = FRESH if previous is None else previous.get("expansion")
                child, expansion = self.expand(rev, self.limits["limit"], prior)
                if child is not None and child.id not in revisions:
                    submit(child, "derived")
                record["expansion"] = expansion
            records.append(record)

        submit(self.space.seed, "seed")
        for patch in self.patches:
            base = patch.get("base") if type(patch) is dict else None
            if type(base) is not str or base not in revisions:
                raise Diagnostic("E_STALE", "/patch/base", "known earlier revision", base)
            submit(self.space.apply(revisions[base], patch), "agent")

        if saved is not FRESH:
            fields(saved, "/checkpoint", snapshot().keys())
            if saved["schema"] != SCHEMA or identity("scope", saved["scope"]) != identity("scope", self.scope):
                raise Diagnostic("E_SCOPE", "/checkpoint", "same host experiment", "mismatch")
            if type(saved["records"]) is not list:
                raise Diagnostic("E_EVIDENCE", "/records", "candidate prefix", "invalid")
            for previous in saved["records"]:
                if not pending or type(previous) is not dict:
                    raise Diagnostic("E_EVIDENCE", "/records", "candidate prefix", "invalid")
                step(previous)
            if identity(SCHEMA, saved) != identity(SCHEMA, snapshot()):
                raise Diagnostic("E_EVIDENCE", "/checkpoint", "reconstructed search prefix", "mismatch")
        while pending and budget:
            step()
            budget -= 1
        return snapshot(), revisions
