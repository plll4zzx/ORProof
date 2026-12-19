"""Training-only selection under a fixed host policy. Held-out values never enter ranking."""
from copy import deepcopy

from core.math import Diagnostic, canonical, fields, identity, scalar
from .queue import FRESH, screen

POLICY = "orproof.evaluation.v1"
FREEZE = "orproof.selection.v1"
OUTCOME = "orproof.evaluation-result.v1"
COST = ("steps", "reads", "writes", "comparisons")


def validate(policy, task):
    fields(policy, "/evaluation", ("schema", "task", "training", "held_out", "limits",
                                   "comparison", "metrics", "aggregation"))
    if policy["schema"] != POLICY or policy["task"] != task.id:
        raise Diagnostic("E_SCOPE", "/evaluation", [POLICY, task.id], [policy["schema"], policy["task"]])
    seen = set()
    for key in ("training", "held_out"):
        group = policy[key]
        if type(group) is not list or not group:
            raise Diagnostic("E_SCOPE", "/"+key, "nonempty instance manifest", group)
        for item in group:
            if type(item) is not str or len(item) != 64 or not set(item) <= set("0123456789abcdef"):
                raise Diagnostic("E_SCOPE", "/"+key, "instance identity", item)
            if item in seen:
                raise Diagnostic("E_SPLIT", "/"+key, "distinct, disjoint inputs", item)
            seen.add(item)
    limits = policy["limits"]
    fields(limits, "/limits", ("candidates", "paths", "fuel", "limit"))
    for name, n in limits.items():
        if type(n) is not int or n < (0 if name == "candidates" else 1):
            raise Diagnostic("E_BUDGET", "/limits/"+name, "integer budget", n)
    metrics, mode = policy["metrics"], policy["comparison"]
    available = set(COST).intersection(task.computation.cost_units)
    if (type(metrics) is not list or any(x not in ("objective", *available) for x in metrics)
            or len(set(metrics)) != len(metrics) or mode not in ("lexicographic", "pareto", "all")
            or (mode == "all") != (not metrics) or policy["aggregation"] != "mean_of_worst_paths"):
        raise Diagnostic("E_METRIC", "/evaluation", "explicit metric order or all without metrics", metrics)
    return {k: v for k, v in limits.items() if k != "candidates"}


def _means(trials, metrics, direction):
    # Each instance has equal weight regardless of how many legal actions it admits.
    result = {}
    for name in metrics:
        adverse = min if name == "objective" and direction == "maximize" else max

        def value(path):
            v = path["objective"] if name == "objective" else path["counts"].get(name)
            return scalar("Rat", v, "/trial/"+name)

        result[name] = sum(adverse(value(p) for p in t["paths"]) for t in trials)/len(trials)
    return result


def rank(policy, direction, scores):
    """The host passes only eligible scores. Pareto ties retain every equivalent point."""
    mode = policy["comparison"]
    if mode == "all":
        return sorted(scores), None
    keys = {k: tuple(-row[m] if m == "objective" and direction == "maximize" else row[m]
                     for m in policy["metrics"]) for k, row in scores.items()}
    if mode == "lexicographic":
        order = sorted(keys, key=lambda k: (keys[k], k))
        return order[:1], order

    def dominates(a, b):
        return a != b and all(x <= y for x, y in zip(a, b))

    return sorted(k for k, v in keys.items() if not any(dominates(u, v) for u in keys.values())), None


def _serialize(scores):
    return {k: canonical(v) for k, v in scores.items()}


class Experiment:
    """Only the host supplies certify. It must regenerate evidence for the original task."""

    def __init__(self, queue, policy, certify, proof_rule):
        self.queue, self.certify = queue, certify
        self.task = queue.space.task
        self.policy = deepcopy(policy)
        self.scope = identity(FREEZE, [queue.scope, self.policy, proof_rule])
        self.proof_rule = proof_rule
        self._check_scope()

    @property
    def direction(self):
        return self.task.contract.problem.direction

    def _check_scope(self):
        queue = self.queue
        if (validate(self.policy, self.task) != queue.limits
                or [x.id for x in queue.instances] != self.policy["training"]
                or queue.space.inspect() != queue.scope["space"]
                or queue.patches != queue.scope["patches"] or queue.points != queue.scope["points"]
                or identity(FREEZE, [queue.scope, self.policy, self.proof_rule]) != self.scope):
            raise Diagnostic("E_SCOPE", "/queue", "unchanged inputs, grammar, metrics and limits", "mismatch")

    def freeze(self, saved=FRESH):
        self._check_scope()
        # A replay reconstructs the queue, rechecks the kernel proofs and compares every field.
        budget = self.policy["limits"]["candidates"]
        if saved is FRESH:
            checkpoint, revisions = self.queue.run(budget)
        else:
            if type(saved) is not dict or saved.get("scope") != self.scope:
                raise Diagnostic("E_SCOPE", "/freeze", self.scope, "different experiment")
            checkpoint, revisions = self.queue.run(saved=saved.get("checkpoint"))
            if checkpoint["spent"] > budget or (checkpoint["pending"] and checkpoint["spent"] != budget):
                raise Diagnostic("E_BUDGET", "/checkpoint", "complete budgeted prefix", checkpoint["spent"])
        proofs = self.certify(self.task, checkpoint, revisions)
        scores, excluded = {}, {}
        for row in checkpoint["records"]:
            key = row["revision"]["id"]
            reason = row["status"]
            if reason == "screened":
                evidence = proofs.get(key)
                if evidence is not None and evidence["status"] == "proved":
                    if evidence["program"] != revisions[key].program.id or evidence["task"] != self.task.id:
                        raise Diagnostic("E_SUBJECT", "/proofs/"+key, "matching program and task", "mismatch")
                    scores[key] = _means(row["training"], self.policy["metrics"], self.direction)
                    continue
                reason = "proof_open"
                if (row["expansion"] or {}).get("status") == "no_sufficient_parameter":
                    reason = "no_sufficient_parameter"
            excluded[key] = reason
        chosen, order = rank(self.policy, self.direction, scores)
        stop = "candidate_budget" if checkpoint["pending"] else "queue_exhausted"
        decision = dict(schema=FREEZE, scope=self.scope, policy=deepcopy(self.policy), direction=self.direction,
                        proof_rule=self.proof_rule, checkpoint=checkpoint, proofs=proofs,
                        scores={k: _serialize(v) for k, v in scores.items()}, ranking=order,
                        selected=chosen, excluded=excluded, stop=stop, spent=checkpoint["spent"],
                        programs={key: deepcopy(revisions[key].source) for key in chosen},
                        remaining=[p["revision"]["id"] for p in checkpoint["pending"]],
                        outcome="frozen" if chosen else "no_proved_candidate", class_infeasibility="open")
        decision["id"] = identity(FREEZE, decision)
        if saved is not FRESH and identity(FREEZE, saved) != identity(FREEZE, decision):
            raise Diagnostic("E_EVIDENCE", "/freeze", "reconstructed decision", "mismatch")
        return decision, revisions

    def inputs(self, raw):
        self._check_scope()
        if type(raw) is not list:
            raise Diagnostic("E_SPLIT", "/held_out", "array of input objects", type(raw).__name__)
        instances = tuple(self.task.contract.problem.bind(x) for x in raw)
        if [x.id for x in instances] != self.policy["held_out"]:
            raise Diagnostic("E_SPLIT", "/held_out", "exact ordered held-out manifest", "mismatch")
        return instances

    def _evaluate(self, frozen, revisions, instances):
        if not frozen["selected"]:
            raise Diagnostic("E_SCOPE", "/selected", "frozen candidates", [])
        results = {}
        status = "evaluated"
        for key in frozen["selected"]:
            result = screen(self.queue.space, revisions[key], instances, self.queue.limits)
            trials = result["trials"]
            if result["status"] == "screened":
                result["metrics"] = _serialize(_means(trials, self.policy["metrics"], self.direction))
            elif result["status"] == "refuted":
                status = "inconsistent"
            elif status != "inconsistent":
                status = "incomplete"
            results[key] = result
        return dict(schema=OUTCOME, freeze=frozen["id"], status=status, results=results,
                    inputs=[{k: canonical(v) for k, v in x.parameters} for x in instances],
                    evaluation_only=True, implementation_refinement="open")
