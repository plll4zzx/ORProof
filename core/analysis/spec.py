"""Versioned analysis declarations. Concrete subjects never change the host task."""
from dataclasses import dataclass, asdict
from typing import Optional, Tuple

from core.contracts import Contract
from core.contracts.spec import choice
from core.math import Diagnostic, Vector, canonical, fields, identity, scalar


PHASES = ("preprocess", "train", "query", "compute", "postprocess", "verify")


def _name(value, path):
    if type(value) is not str or not value.strip():
        raise Diagnostic("E_NAME", path, "nonempty identifier", value)
    return value


def _names(values, path):
    if type(values) is not list:
        raise Diagnostic("E_TYPE", path, "list of names", type(values).__name__)
    names = tuple(_name(s, path) for s in values)
    if len(set(names)) != len(names):
        raise Diagnostic("E_DUPLICATE", path, "distinct names", names)
    return tuple(sorted(names))


@dataclass(frozen=True)
class Observation:
    field: str
    when: str
    provenance: str
    granularity: str


@dataclass(frozen=True)
class Oracle:
    name: str
    signature: str
    readable_inputs: tuple
    guarantees: tuple
    failure_exits: tuple
    charges: tuple


@dataclass(frozen=True)
class ComputationModel:
    observations: Tuple[Observation, ...]
    oracles: Tuple[Oracle, ...]
    cost_units: tuple
    charged_phases: tuple
    limits: tuple
    encoding: str
    stream: Optional[str] = None

    @property
    def id(self):
        value = asdict(self)
        if self.stream is None:
            del value["stream"]
            return identity("computation.v1", value)
        return identity("computation.v2", value)

    def require_read(self, field, path, *, position=None, arrived=None):
        """A prefix contains the first 'arrived' elements. Length is an independent input."""
        rule = next((o for o in self.observations if o.field == field), None)
        if rule is None:
            raise Diagnostic("E_UNBOUND", path, "declared input", field)
        if rule.when == "start":
            return
        if (rule.when != "arrival" or type(position) is not int or type(arrived) is not int
                or not 0 <= position < arrived):
            raise Diagnostic("E_VISIBILITY", path, dict(field=field, when=rule.when, arrived=arrived),
                             dict(position=position))

    def check_budget(self, counts):
        """Enforce finite unit limits without assuming undeclared work is free."""
        for unit, limit in self.limits:
            if limit is not None:
                if unit not in counts:
                    raise Diagnostic("E_UNMETERED", "/cost/" + unit, "measured operation", "missing")
                n = scalar("Nat", counts[unit], "/cost/" + unit)
                if n > limit:
                    raise Diagnostic("E_RESOURCE", "/cost/" + unit, limit, n)


def computation_model(problem, raw):
    path = "/analysis/computation"
    keys = ("schema", "observations", "oracles", "cost_units", "charged_phases", "limits", "encoding")
    stream = type(raw) is dict and raw.get("schema") == "orproof.computation.v2"
    fields(raw, path, (*keys, "commit_each") if stream else keys)
    choice(raw["schema"], ("orproof.computation.v1", "orproof.computation.v2"), path + "/schema")
    encoding = choice(raw["encoding"], ("binary", "unary"), path + "/encoding")
    obs = raw["observations"]
    params = {d.name: d.kind for d in problem.params}
    fields(obs, path + "/observations", params)
    observations = []
    for field in sorted(params):
        item = obs[field]
        loc = f"{path}/observations/{field}"
        fields(item, loc, ("when", "provenance", "granularity"))
        when = choice(item["when"], ("start", "arrival", "hidden"), loc + "/when")
        if when == "arrival" and not isinstance(params[field], Vector):
            raise Diagnostic("E_TYPE", loc, "vector for prefix observation", field)
        required = {"start": "whole", "arrival": "prefix", "hidden": "none"}[when]
        choice(item["granularity"], (required,), loc + "/granularity")
        observations.append(Observation(field, when, _name(item["provenance"], loc + "/provenance"),
                                        required))
    units = _names(raw["cost_units"], path + "/cost_units")
    if not units:
        raise Diagnostic("E_UNIT", path + "/cost_units", "at least one cost unit", units)
    phases = _names(raw["charged_phases"], path + "/charged_phases")
    if set(phases) != set(PHASES):
        raise Diagnostic("E_CHARGES", path + "/charged_phases", list(PHASES), phases)
    fields(raw["limits"], path + "/limits", units)
    limits = tuple((u, None if raw["limits"][u] is None else
                    scalar("Nat", raw["limits"][u], path + "/limits/" + u)) for u in units)
    if type(raw["oracles"]) is not dict:
        raise Diagnostic("E_TYPE", path + "/oracles", "oracle map", type(raw["oracles"]).__name__)
    oracles = []
    for name, item in sorted(raw["oracles"].items()):
        loc = f"{path}/oracles/{name}"
        fields(item, loc, ("signature", "readable_inputs", "guarantees", "failure_exits", "charges"))
        inputs = _names(item["readable_inputs"], loc + "/readable_inputs")
        if not set(inputs) <= set(params):
            raise Diagnostic("E_UNBOUND", loc + "/readable_inputs", list(params), inputs)
        charges = item["charges"]
        if type(charges) is not dict or not charges or not set(charges) <= set(units):
            raise Diagnostic("E_CHARGES", loc + "/charges", units, charges)
        costs = tuple((k, scalar("Nat", v, loc + "/charges/" + k)) for k, v in sorted(charges.items()))
        if not any(v for _, v in costs):
            raise Diagnostic("E_CHARGES", loc + "/charges", "positive charge", charges)
        oracles.append(Oracle(_name(name, loc), _name(item["signature"], loc + "/signature"), inputs,
                              _names(item["guarantees"], loc + "/guarantees"),
                              _names(item["failure_exits"], loc + "/failure_exits"), costs))
    decision = None
    if stream:
        decision = _name(raw["commit_each"], path + "/commit_each")
        columns = [params[o.field] for o in observations if o.when == "arrival"]
        outputs = problem.decisions
        if (not columns or len(outputs) != 1 or outputs[0].name != decision or
                not isinstance(outputs[0].kind, Vector) or
                any(c.size != outputs[0].kind.size for c in columns)):
            raise Diagnostic("E_PROTOCOL", path + "/commit_each",
                             "one decision vector aligned with all arriving vectors", decision)
        size = columns[0].size
        if isinstance(size, str) and obs[size]["when"] != "start":
            raise Diagnostic("E_PROTOCOL", path + "/observations/" + size, "public length", obs[size]["when"])
    return ComputationModel(tuple(observations), tuple(oracles), units, phases, limits, encoding, decision)


@dataclass(frozen=True)
class AlgorithmClass:
    problem: str
    domain: tuple
    computation: str
    membership: str
    revision: str

    @property
    def id(self):
        return identity("algorithm-class.v1", asdict(self))


@dataclass(frozen=True)
class AnalysisTask:
    contract: Contract
    computation: ComputationModel
    algorithm_class: AlgorithmClass
    target: int
    trust: str

    @property
    def guarantee(self):
        return self.contract.guarantees[self.target]

    @property
    def reference(self):
        g = self.guarantee
        return dict(problem=self.contract.problem.id, direction=self.contract.problem.direction,
                    domain=self.algorithm_class.domain,
                    kind="feasibility" if g.kind == "feasible" else g.reference or "optimum",
                    bound=g.bound.key() if g.bound else None, baselines=canonical(g.baselines))

    @property
    def reference_id(self):
        return identity("reference.v1", self.reference)

    @property
    def id(self):
        return identity("analysis-task.v1", [self.contract.id, self.computation.id, self.algorithm_class.id,
                                              self.target, self.reference_id, self.trust])

    def describe(self):
        g = self.guarantee
        minimize = self.contract.problem.direction == "minimize"
        if g.kind == "feasible":
            violation = None
        elif g.kind == "ratio":
            violation = "C - rho * B" if minimize else "B - rho * C"
        else:
            violation = "C - B" if minimize else "B - C"
            if g.kind == "additive":
                violation += " - epsilon"
        return dict(schema="orproof.analysis-report.v1", task=self.id, contract=self.contract.id,
                    computation=self.computation.id, algorithm_class=self.algorithm_class.id,
                    membership=self.algorithm_class.membership, reference=self.reference,
                    reference_id=self.reference_id, scope=self.contract.scope, actions=self.contract.actions,
                    trust=self.trust, target=self.target, kind=g.kind, amount=canonical(g.amount),
                    violation=violation, extremum="supremum" if violation else None,
                    comparison="<= 0" if violation else None)

    def bind_subject(self, program, selector=None):
        _name(program, "/subject/program")
        if self.contract.actions == "fixed":
            _name(selector, "/subject/selector")
        elif selector is not None:
            raise Diagnostic("E_QUANTIFIER", "/subject/selector", "all allowed actions", selector)
        return AnalysisProblem(self, program, selector)


@dataclass(frozen=True)
class AnalysisProblem:
    task: AnalysisTask
    program: str
    selector: Optional[str]

    @property
    def id(self):
        return identity("analysis-problem.v1", [self.task.id, self.program, self.selector])

    def goals(self):
        names = ["initial", "definedness", "progress", "termination", "observation_permissions",
                 "budget", "membership", "exit_coverage", "feasibility"]
        if self.task.guarantee.kind != "feasible":
            names.extend(["reference_validity", "quality"])
        if self.task.contract.stop in ("decision", "bounded"):
            names.append("infeasibility")
        if self.task.contract.stop == "bounded":
            names.append("partial_coverage")
        return [dict(kind=k, id=identity("analysis-goal.v1", [self.id, k]), status="open") for k in names]


def declare_analysis(contract, raw):
    path = "/analysis"
    fields(raw, path, ("schema", "computation", "algorithm_class", "target", "trust"))
    choice(raw["schema"], ("orproof.analysis.v1",), path + "/schema")
    target = scalar("Nat", raw["target"], path + "/target")
    if target >= len(contract.guarantees):
        raise Diagnostic("E_INDEX", path + "/target", len(contract.guarantees), target)
    choice(contract.guarantees[target].kind, ("optimal", "ratio", "additive", "nonworse", "feasible"),
           path + "/target")
    model = computation_model(contract.problem, raw["computation"])
    spec = raw["algorithm_class"]
    loc = path + "/algorithm_class"
    fields(spec, loc, ("schema", "membership", "revision"))
    choice(spec["schema"], ("orproof.algorithm-class.v1",), loc + "/schema")
    membership = choice(spec["membership"], ("total", "deterministic_total"), loc + "/membership")
    domain = (contract.scope, tuple(i.id for i in contract.instances))
    cls = AlgorithmClass(contract.problem.id, domain, model.id, membership, _name(spec["revision"], loc))
    trust = choice(raw["trust"], ("exact_finite", "lean"), path + "/trust")
    return AnalysisTask(contract, model, cls, target, trust)
