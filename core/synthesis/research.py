"""Host-owned AND/OR proof search. External edits can supply data, never a checker."""
from copy import deepcopy
from dataclasses import dataclass
from graphlib import CycleError, TopologicalSorter
from typing import Callable

from core.derivation import Derivation
from core.math import Diagnostic, identity

KINDS = ("change_model", "change_program", "change_abstraction", "propose_lemma", "provide_proof")


@dataclass(frozen=True)
class Proposal:
    name: str
    parent: str
    kind: str
    edits: dict
    new_goals: tuple
    combine_rule: str
    origin: str
    cost_estimate: int
    check: Callable

    def record(self):
        return dict(parent=self.parent, kind=self.kind, edits=deepcopy(self.edits),
                    new_goals=list(self.new_goals), combine_rule=self.combine_rule,
                    origin=self.origin, cost_estimate=self.cost_estimate)


@dataclass(frozen=True)
class Pending:
    """An inconclusive attempt cannot discharge a premise."""
    evidence: dict


class Research:
    def __init__(self, task):
        self._task = deepcopy(task)
        self._claims = {}
        self._alternatives = {}
        self._rules = {}

    def goal(self, name, statement, *, environment, assumptions, scope, allow):
        if name in self._claims:
            raise Diagnostic("E_DUPLICATE", "/goals", "unique goal", name)
        claim = dict(task=identity("research.task", self._task), statement=statement,
                     environment=environment, assumptions=assumptions, scope=scope)
        self._claims[name] = deepcopy(claim)
        self._alternatives[name] = tuple(allow)

    def register(self, proposal):
        p = proposal
        if p.name in self._rules:
            raise Diagnostic("E_DUPLICATE", "/rules", "unique proposal", p.name)
        if p.kind not in KINDS or p.kind not in self._alternatives.get(p.parent, ()):
            raise Diagnostic("E_AUTHORITY", "/rules/" + p.name, "authorized edit", p.kind)
        if (p.origin not in ("human", "agent", "host", "library") or
                type(p.cost_estimate) is not int or p.cost_estimate < 1 or
                len(set(p.new_goals)) != len(p.new_goals)):
            raise Diagnostic("E_PROPOSAL", "/rules", "origin, positive cost and distinct premises", p.name)
        self._rules[p.name] = p

    def run(self, root, budget, withdraw=(), *, meter=None):
        if type(budget) is not int or budget < 0:
            raise Diagnostic("E_BUDGET", "/budget", "nonnegative integer", budget)
        removed = sorted(set(withdraw))
        if root not in self._claims or any(name not in self._rules for name in removed):
            raise Diagnostic("E_DEPENDENCY", "/search", "known root and proposals", [root, removed])
        options = {name: [] for name in self._claims}
        dependencies = {name: [] for name in self._claims}
        for p in sorted(self._rules.values(), key=lambda x: (x.cost_estimate, x.name)):
            for dep in p.new_goals:
                if dep not in options:
                    raise Diagnostic("E_DEPENDENCY", "/rules/" + p.name, "known goal", dep)
            options[p.parent].append(p)
            dependencies[p.parent].extend(p.new_goals)
        try:
            TopologicalSorter(dependencies).prepare()
        except CycleError as exc:
            raise Diagnostic("E_CYCLE", "/rules", "acyclic proposals", exc.args[1]) from exc
        spec = {k: v.record() for k, v in self._rules.items()}
        revision = identity("research.v1", [root, self._claims, self._alternatives, spec, removed])
        graph = Derivation()
        attempts, frontier, results = [], [], {}

        def visit(name):
            # No cross-revision cache. Only a resolved goal with its selected
            # dependencies can be shared in this evaluation.
            if name in graph.goals:
                return
            claim = self._claims[name]
            paths = []
            for p in options[name]:
                parents, evidence = [], {}
                if p.name in removed:
                    status = "withdrawn"
                else:
                    for dep in p.new_goals:
                        visit(dep)
                        parents.append("goal/" + dep)
                    states = [graph.goals[g]["status"] for g in p.new_goals]
                    if "open" in states:
                        status = "blocked"
                    elif "unknown" in states:
                        status = "unknown"
                    elif len(attempts) == budget:
                        frontier.append(p.name)
                        status = "unknown"
                    else:
                        attempts.append(p.name)
                        args = {g: deepcopy(results[g]) for g in p.new_goals}
                        if meter is not None:
                            meter.begin("rule", p.name, [claim, spec[p.name], args])
                        try:
                            checked = p.check(deepcopy(p.edits), args)
                            if isinstance(checked, Pending):
                                status, evidence = "unknown", checked.evidence
                            else:
                                if type(checked) is not dict:
                                    raise TypeError("a rule must return checked evidence or Pending")
                                status, evidence = "proved", checked
                        except Diagnostic as exc:
                            status = "unknown" if exc.code == "E_BUDGET" else "rejected"
                            evidence = dict(diagnostic=exc.record())
                        if meter is not None:
                            meter.finish(status, evidence)
                statement = dict(claim=claim, proposal=spec[p.name], evidence=identity("checked", evidence))
                paths.append(graph.add("apply/" + p.name, "application", statement, status, parents,
                                       evidence=evidence))
            if not paths:
                paths.append(graph.add("missing/" + name, "application", dict(claim=claim), "open"))
            graph.resolve(name, claim, paths)
            selected = graph.goals[name]["selected"]
            if selected:
                results[name] = graph.nodes[selected]["evidence"]

        visit(root)
        return dict(schema="orproof.research.v1", task=deepcopy(self._task), root=root, revision=revision,
                    budget=budget, spent=len(attempts), attempts=attempts, frontier=frontier,
                    withdrawn=removed, proposals=spec, goals=graph.goals, nodes=graph.nodes,
                    status=graph.goals[root]["status"], result=results.get(root))


def replay(expected, actual):
    """Compare the whole archive with a fresh search under host-supplied inputs."""
    if identity("research.archive", expected) != identity("research.archive", actual):
        raise Diagnostic("E_REPLAY", "/report", "matching host reconstruction", "mismatch")
    return actual
