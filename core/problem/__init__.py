"""Immutable symbolic problems and separately identified instances."""
from dataclasses import dataclass
from typing import Tuple, Union

from core.math import (Diagnostic, NUMERIC, SCALARS, Term, Vector, canonical,
                       elaborate, fields, identity, require_kind, scalar)


def _names(obj, path):
    if type(obj) is not dict:
        raise Diagnostic("E_TYPE", path, "object", type(obj).__name__)
    for name in obj:
        if type(name) is not str or not name.isidentifier():
            raise Diagnostic("E_NAME", path, "identifier", name)


def _type(spec, scalars, path):
    if spec in SCALARS:
        return spec
    if type(spec) is list and len(spec) == 3 and spec[0] == "Vec":
        _, n, kind = spec
        if not (type(n) is int and n >= 0 or type(n) is str and scalars.get(n) == "Nat"):
            raise Diagnostic("E_DIMENSION", path + "/1", "natural size or Nat parameter", n)
        if kind not in SCALARS:
            raise Diagnostic("E_TYPE", path + "/2", list(SCALARS), kind)
        return Vector(n, kind)
    raise Diagnostic("E_TYPE", path, "scalar or Vec", spec)


@dataclass(frozen=True)
class Declaration:
    name: str
    kind: Union[str, Vector]
    domain: Tuple[int, ...] = ()

    def key(self):
        k = self.kind
        return [self.name, ["Vec", k.size, k.element] if isinstance(k, Vector) else k, self.domain]

    def bind(self, values, sizes, path):
        path += "/" + self.name
        value = values[self.name]

        def one(kind, v, loc):
            x = scalar(kind, v, loc)
            if self.domain and not self.domain[0] <= x <= self.domain[1]:
                raise Diagnostic("E_DOMAIN", loc, list(self.domain), x)
            return x

        if not isinstance(self.kind, Vector):
            return one(self.kind, value, path)
        size = self.kind.size
        n = size if type(size) is int else sizes[size]
        if type(value) not in (list, tuple) or len(value) != n:
            actual = len(value) if type(value) in (list, tuple) else type(value).__name__
            raise Diagnostic("E_SHAPE", path, n, actual)
        return tuple(one(self.kind.element, v, f"{path}/{i}") for i, v in enumerate(value))


@dataclass(frozen=True)
class Problem:
    params: Tuple[Declaration, ...]
    decisions: Tuple[Declaration, ...]
    assumptions: Tuple[Term, ...]
    constraints: Tuple[Term, ...]
    objective: Term
    direction: str

    @property
    def id(self):
        return identity("problem", [[d.key() for d in self.params], [d.key() for d in self.decisions],
                                    [t.key() for t in self.assumptions], [t.key() for t in self.constraints],
                                    self.objective.key(), self.direction])

    def bind(self, data):
        fields(data, "/data", (d.name for d in self.params))
        env = {}
        for d in self.params:
            env[d.name] = d.bind(data, env, "/data")
        for t in self.assumptions:
            if not t.evaluate(env):
                raise Diagnostic("E_ASSUMPTION", t.path, True, False)
        return Instance(self, tuple(env.items()))


@dataclass(frozen=True)
class Evaluation:
    feasible: bool
    objective: object
    direction: str
    constraints: Tuple[bool, ...]


@dataclass(frozen=True)
class Instance:
    problem: Problem
    parameters: tuple

    @property
    def id(self):
        return identity("instance", [self.problem.id, canonical(self.parameters)])

    def evaluate(self, point):
        env = dict(self.parameters)
        fields(point, "/point", (d.name for d in self.problem.decisions))
        for d in self.problem.decisions:
            env[d.name] = d.bind(point, env, "/point")
        checks = tuple(t.evaluate(env) for t in self.problem.constraints)
        return Evaluation(all(checks), self.problem.objective.evaluate(env),
                          self.problem.direction, checks)


def declare(spec):
    fields(spec, "", ("schema", "params", "decisions", "assumptions", "constraints",
                      "objective", "direction"))
    if spec["schema"] != "orproof.problem.v1":
        raise Diagnostic("E_SCHEMA", "/schema", "orproof.problem.v1", spec["schema"])
    if spec["direction"] not in ("minimize", "maximize"):
        raise Diagnostic("E_DIRECTION", "/direction", ["minimize", "maximize"], spec["direction"])
    params, decisions = spec["params"], spec["decisions"]
    _names(params, "/params")
    _names(decisions, "/decisions")
    symbols = {k: _type(v, params, "/params/" + k) for k, v in params.items()}
    # Bind all scalar dimensions before any vector, independent of JSON key order.
    order = sorted(symbols, key=lambda k: (isinstance(symbols[k], Vector), k))
    inputs = tuple(Declaration(k, symbols[k]) for k in order)

    def predicates(field):
        if type(spec[field]) is not list:
            raise Diagnostic("E_TYPE", "/" + field, "list", type(spec[field]).__name__)
        terms = tuple(elaborate(v, symbols, f"/{field}/{i}") for i, v in enumerate(spec[field]))
        for t in terms:
            require_kind(t, ("Bool",))
        return terms

    assumptions = predicates("assumptions")
    outputs = []
    for name in sorted(decisions):
        path = "/decisions/" + name
        if name in params:
            raise Diagnostic("E_DUPLICATE", path, "fresh name", name)
        entry = decisions[name]
        fields(entry, path, ("type", "domain"))
        kind = _type(entry["type"], params, path + "/type")
        base = kind.element if isinstance(kind, Vector) else kind
        if base not in ("Nat", "Int"):
            raise Diagnostic("E_TYPE", path + "/type", "integer decision", base)
        domain = entry["domain"]
        if (type(domain) is not list or len(domain) != 2 or
                not all(type(x) is int for x in domain) or domain[0] > domain[1] or
                (base == "Nat" and domain[0] < 0)):
            raise Diagnostic("E_DOMAIN", path + "/domain", "nonempty integer interval", domain)
        outputs.append(Declaration(name, kind, tuple(domain)))
        symbols[name] = kind
    constraints = predicates("constraints")
    objective = elaborate(spec["objective"], symbols, "/objective")
    require_kind(objective, NUMERIC)
    return Problem(inputs, tuple(outputs), assumptions, constraints, objective, spec["direction"])
