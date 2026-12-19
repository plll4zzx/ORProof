"""Provenance and transfer directions for alternative encodings of one task.

Registration records intended maps and their obligations. Only a separate
checker can establish an instance fact or a theorem about a transformation.
"""
from dataclasses import asdict, dataclass
from typing import Tuple

from core.math import Diagnostic, Term, fields, identity, require_kind, NUMERIC
from core.problem import Instance


@dataclass(frozen=True)
class Rule:
    key: str
    revision: str
    owner: str
    source: str
    interpretation: str
    hardness: str
    priority: int
    approval: str

    @classmethod
    def read(cls, key, spec):
        path = f"/rules/{key}"
        fields(spec, path, ("revision", "owner", "source", "interpretation", "hardness",
                            "priority", "approval"))
        for name, allowed in (("hardness", ("hard", "soft", "objective")),
                              ("approval", ("unconfirmed", "synthetic", "confirmed"))):
            if spec[name] not in allowed:
                raise Diagnostic("E_CHOICE", path + "/" + name, allowed, spec[name])
        if type(spec["priority"]) is not int or spec["priority"] < 0:
            raise Diagnostic("E_RANGE", path + "/priority", "Nat", spec["priority"])
        for name in ("revision", "owner", "source", "interpretation"):
            if type(spec[name]) is not str or not spec[name].strip():
                raise Diagnostic("E_SOURCE", path + "/" + name, "nonempty text", spec[name])
        return cls(key=key, **spec)


@dataclass(frozen=True)
class Clause:
    rule: Rule
    original_terms: Tuple[str, ...]
    data_fields: Tuple[str, ...]


@dataclass(frozen=True)
class Root:
    instance: Instance
    snapshot: str
    secondary: Tuple[Term, ...]
    clauses: Tuple[Clause, ...]

    def __post_init__(self):
        unique = {c.rule.key for c in self.clauses}
        if not unique or len(unique) != len(self.clauses):
            raise Diagnostic("E_RULES", "/rules", "distinct nonempty sources", sorted(unique))
        for term in self.secondary:
            require_kind(term, NUMERIC)
        known = {t.path for t in self.instance.problem.constraints + self.objectives}
        linked = set()
        for c in self.clauses:
            if not c.data_fields or not c.original_terms:
                raise Diagnostic("E_TRACE", "/rules/" + c.rule.key, "data and terms", "missing")
            linked.update(c.original_terms)
        if known != linked:
            raise Diagnostic("E_TRACE", "/rules", sorted(known), sorted(linked))

    @property
    def objectives(self):
        return (self.instance.problem.objective, *self.secondary)

    @property
    def id(self):
        return identity("root.v1", [self.instance.id, self.snapshot, [t.id for t in self.objectives],
                                    [asdict(c) for c in self.clauses]])

    def evaluate(self, point):
        """Recheck all original rows and recompute the full lexicographic score."""
        result = self.instance.evaluate(point)
        failed = {t.path for t, holds in zip(self.instance.problem.constraints, result.constraints)
                  if not holds}
        env = dict(self.instance.parameters)
        for d in self.instance.problem.decisions:
            env[d.name] = d.bind(point, env, "/point")
        return dict(feasible=result.feasible,
                    score=(result.objective, *(term.evaluate(env) for term in self.secondary)),
                    failed_terms=sorted(failed),
                    failed_rules=[c.rule.key for c in self.clauses if failed.intersection(c.original_terms)])


@dataclass(frozen=True)
class Link:
    rule: str
    rows: Tuple[str, ...]
    treatment: str = "encoded"


@dataclass(frozen=True)
class Formulation:
    root: Root
    name: str
    encoded: str
    relation: str
    encoder: str
    decoder: str
    objective_map: Tuple[str, ...]
    links: Tuple[Link, ...]
    parameter_map: Tuple[Tuple[str, Tuple[str, ...]], ...]

    def __post_init__(self):
        if self.relation not in ("exact", "relaxation", "restriction"):
            raise Diagnostic("E_RELATION", "/relation", "known transfer direction", self.relation)
        names = [name for name, _ in self.parameter_map]
        if not names or len(set(names)) != len(names):
            raise Diagnostic("E_PARAMETER_MAP", "/parameters", "distinct axes", names)
        expected = {c.rule.key for c in self.root.clauses}
        keys = {l.rule for l in self.links}
        if keys != expected or len(keys) != len(self.links):
            raise Diagnostic("E_TRACE", "/links", sorted(expected), [l.rule for l in self.links])
        if (len(self.objective_map) != len(self.root.objectives)
                or not all(self.objective_map) or not self.encoder or not self.decoder):
            raise Diagnostic("E_MAP", "/maps", "both codecs and every objective", self.objective_map)
        omitted = set()
        for link in self.links:
            path = "/links/" + link.rule
            if link.treatment == "relaxed":
                omitted.add(link.rule)
                if link.rows:
                    raise Diagnostic("E_TRACE", path, "no row for dropped rule", link.rows)
            elif link.treatment != "encoded" or not link.rows or not all(link.rows):
                raise Diagnostic("E_TRACE", path, "nonempty encoding", link.rows)
        if bool(omitted) != (self.relation == "relaxation"):
            raise Diagnostic("E_RELATION", "/links", self.relation, sorted(omitted))

    @property
    def id(self):
        return identity("formulation.v1", [self.root.id, self.name, self.encoded, self.relation,
                                           self.encoder, self.decoder, self.objective_map,
                                           [asdict(l) for l in self.links], self.parameter_map])

    @property
    def transfers(self):
        dual = "lower" if self.root.instance.problem.direction == "minimize" else "upper"
        if self.relation == "relaxation":
            return (dual, "infeasible")
        if self.relation == "restriction":
            return ("feasible", "upper" if dual == "lower" else "lower")
        return ("feasible", "infeasible", "lower", "upper", "optimal")

    def require_transfer(self, goal):
        if goal not in self.transfers:
            raise Diagnostic("E_TRANSFER", "/goal", list(self.transfers), goal)

    def trace(self):
        by_rule = {c.rule.key: c for c in self.root.clauses}
        rules = {}
        reverse = {}
        for link in self.links:
            rules[link.rule] = dict(**asdict(by_rule[link.rule]), rows=link.rows,
                                    treatment=link.treatment)
            for row in link.rows:
                reverse.setdefault(row, []).append(link.rule)
        order = [dict(term=t.path, priority=i, direction=self.root.instance.problem.direction,
                      mapping=mapping) for i, (t, mapping) in enumerate(
                          zip(self.root.objectives, self.objective_map), start=1)]
        return dict(id=self.id, name=self.name, root=self.root.id, encoded=self.encoded,
                    relation=self.relation, encoder=self.encoder, decoder=self.decoder,
                    preference="lexicographic", objectives=order, parameters=dict(self.parameter_map),
                    transfer_directions=self.transfers,
                    rules=rules, rows=reverse, family_proof="open")


def register(root, forms):
    """Encodings of a different snapshot, even of the same problem, cannot enter the set."""
    result = {}
    for form in forms:
        if form.root.id != root.id:
            raise Diagnostic("E_SCOPE", "/formulations/" + form.name, root.id, form.root.id)
        if form.name in result:
            raise Diagnostic("E_DUPLICATE", "/formulations", "unique name", form.name)
        result[form.name] = form
    return result
