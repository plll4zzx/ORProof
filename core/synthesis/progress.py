"""Strictly ordered reuse of a live, previously checked gap search prefix."""
from copy import deepcopy
from dataclasses import dataclass

from core.math import Diagnostic, identity
from .gap import _search


@dataclass(frozen=True)
class Step:
    key: str
    value: object
    failure: object
    work: dict
    seed_closed: bool


class Progress:
    """Host-only objects. Recovery recreates these from commands, never from JSON."""
    def __init__(self, previous=()):
        self.previous = previous
        self.steps = []

    def wrap(self, study, rule, check):
        def evaluate(edits, deps):
            key = identity("gap.step.v1",[study.parent,rule,edits,deps,study.seed_closed])
            index = len(self.steps)
            if index < len(self.previous):
                step = self.previous[index]
                if step.key != key:
                    raise Diagnostic("E_PREFIX","/steps/"+str(index),key,step.key)
                study.work.update(step.work)
                study.seed_closed = step.seed_closed
            else:
                try:
                    value, failure = check(edits,deps), None
                except Diagnostic as exc:
                    value, failure = None, exc.record()
                step = Step(key,value,failure,study.work.copy(),study.seed_closed)
            self.steps.append(step)
            if step.failure is not None:
                raise Diagnostic(**step.failure)
            return deepcopy(step.value)
        return evaluate

    def advance(self, spec, actions, allowance):
        prior = len(self.previous)
        report = _search(spec, actions=actions, budget=prior+allowance, prefix=self)
        graph = report["graph"]
        if len(self.steps) != graph["spent"] or graph["spent"] < prior:
            raise Diagnostic("E_PREFIX","/steps","unchanged earlier checks",graph["attempts"])
        # A mathematical report must be identical to a cold run at exactly
        # the consumed budget, regardless of where the host paused.
        graph["budget"] = graph["spent"]
        before = self.previous[-1].work if prior else {}
        delta = {k:v-before.get(k,0) for k,v in report["work"].items()}
        delta["rule_attempts"] -= prior
        return report, tuple(self.steps), delta
