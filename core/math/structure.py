"""User-defined structures with one carrier and natural-valued operations.

Applications are interned as typed leaves of ordinary arithmetic terms. Binder
and operation names are resolved to slots before any term reaches a backend.
"""
from dataclasses import dataclass
from itertools import product

from .data import Diagnostic, fields, identity, scalar
from .terms import Term, elaborate, require_kind


def _names(names, path):
    for name in names:
        if type(name) is not str or not name.isidentifier():
            raise Diagnostic("E_NAME", path, "identifier", name)


def _schema(spec, schema, keys):
    fields(spec, "", ("schema", *keys))
    if spec["schema"] != schema:
        raise Diagnostic("E_SCHEMA", "/schema", schema, spec["schema"])


def _slots(names, variables, arity, path):
    if type(names) is not list or len(names) != arity:
        raise Diagnostic("E_ARITY", path, arity, names)
    for name in names:
        if name not in variables:
            raise Diagnostic("E_UNBOUND", path, list(variables), name)
    return tuple(variables.index(n) for n in names)


@dataclass(frozen=True)
class Law:
    arity: int
    calls: tuple
    predicate: Term

    def key(self):
        return [self.arity, self.calls, self.predicate.key()]


def _law(spec, ops, path):
    fields(spec, path, ("forall", "body"))
    variables = spec["forall"]
    if type(variables) is not list or not variables:
        raise Diagnostic("E_BINDER", path + "/forall", "nonempty list", variables)
    _names(variables, path + "/forall")
    if len(set(variables)) != len(variables):
        raise Diagnostic("E_DUPLICATE", path + "/forall", "distinct variables", variables)
    calls = []

    def intern(expr, loc):
        if type(expr) is int and expr >= 0:
            return expr
        if type(expr) is not list or not expr:
            raise Diagnostic("E_TERM", loc, "Nat or application", expr)
        if expr[0] == "call" and len(expr) >= 2:
            name = expr[1]
            if type(name) is not str or name not in ops:
                raise Diagnostic("E_OPERATION", loc + "/1", list(ops), name)
            args = _slots(expr[2:], variables, ops[name], loc)
            call = (tuple(ops).index(name), args)
            if call not in calls:
                calls.append(call)
            return str(calls.index(call))
        if expr[0] not in ("+", "==", "<=", "<") or len(expr) != 3:
            raise Diagnostic("E_TERM", loc, "addition or comparison", expr)
        return [expr[0], intern(expr[1], loc + "/1"), intern(expr[2], loc + "/2")]

    body = intern(spec["body"], path + "/body")
    term = elaborate(body, {str(i): "Nat" for i in range(len(calls))}, path + "/body")
    require_kind(term, ("Bool",))
    return Law(len(variables), tuple(calls), term)


@dataclass(frozen=True)
class Structure:
    operations: tuple
    laws: tuple

    @property
    def id(self):
        return identity("structure.v1", [self.operations, [(k, v.key()) for k, v in self.laws]])

    def bind(self, spec):
        _schema(spec, "orproof.structure-instance.v1", ("size", "tables"))
        n = scalar("Nat", spec["size"], "/size")
        if n == 0:
            raise Diagnostic("E_RANGE", "/size", "nonempty carrier", n)
        fields(spec["tables"], "/tables", (name for name, _ in self.operations))

        def table(node, depth, path):
            if depth == 0:
                return scalar("Nat", node, path)
            if type(node) is not list or len(node) != n:
                raise Diagnostic("E_SHAPE", path, n, len(node) if type(node) is list else type(node).__name__)
            return tuple(table(v, depth - 1, f"{path}/{i}") for i, v in enumerate(node))

        tables = tuple(table(spec["tables"][k], arity, "/tables/" + k) for k, arity in self.operations)
        return StructureInstance(self, n, tables)


def declare_structure(spec):
    _schema(spec, "orproof.structure.v1", ("operations", "laws"))
    for key in ("operations", "laws"):
        if type(spec[key]) is not dict:
            raise Diagnostic("E_TYPE", "/" + key, "object", type(spec[key]).__name__)
        _names(spec[key], "/" + key)
    ops = dict(sorted(spec["operations"].items()))
    for name, arity in ops.items():
        if type(arity) is not int or not 1 <= arity <= 4:
            raise Diagnostic("E_ARITY", "/operations/" + name, "1..4", arity)
    laws = tuple((k, _law(v, ops, "/laws/" + k)) for k, v in sorted(spec["laws"].items()))
    return Structure(tuple(ops.items()), laws)


@dataclass(frozen=True)
class StructureInstance:
    structure: Structure
    size: int
    tables: tuple

    @property
    def id(self):
        return identity("structure-instance.v1", [self.structure.id, self.size, self.tables])

    def call(self, operation, *args):
        ops = dict(self.structure.operations)
        if operation not in ops:
            raise Diagnostic("E_NOT_EXECUTABLE", "/call", list(ops), operation)
        if len(args) != ops[operation]:
            raise Diagnostic("E_ARITY", "/call", ops[operation], len(args))
        out = self.tables[tuple(ops).index(operation)]
        for i, arg in enumerate(args):
            if type(arg) is not int or not 0 <= arg < self.size:
                raise Diagnostic("E_INDEX", f"/call/{i}", f"Fin({self.size})", arg)
            out = out[arg]
        return out

    def counterexample(self, law, limit=100000):
        if self.size ** law.arity > limit:
            raise Diagnostic("E_BUDGET", law.predicate.path, limit, self.size ** law.arity)
        for args in product(range(self.size), repeat=law.arity):
            values = {str(i): self.call(self.structure.operations[op][0], *(args[j] for j in slots))
                      for i, (op, slots) in enumerate(law.calls)}
            if not law.predicate.evaluate(values):
                return dict(arguments=list(args), values=values)
        return None


@dataclass(frozen=True)
class Rule:
    structure: Structure
    uses: tuple
    conclusion: Law

    @property
    def id(self):
        return identity("rule.v1", [self.structure.id, self.uses, self.conclusion.key()])

    @property
    def required(self):
        return tuple(sorted({index for index, _ in self.uses}))


def declare_rule(structure, spec):
    _schema(spec, "orproof.theorem.v1", ("uses", "conclusion"))
    claim = _law(spec["conclusion"], dict(structure.operations), "/conclusion")
    laws = dict(structure.laws)
    if type(spec["uses"]) is not list:
        raise Diagnostic("E_TYPE", "/uses", "list", type(spec["uses"]).__name__)
    uses = []
    for i, item in enumerate(spec["uses"]):
        path = f"/uses/{i}"
        fields(item, path, ("law", "at"))
        name = item["law"]
        if type(name) is not str or name not in laws:
            raise Diagnostic("E_MISSING_LAW", path + "/law", list(laws), name)
        args = _slots(item["at"], spec["conclusion"]["forall"], laws[name].arity, path + "/at")
        uses.append((tuple(laws).index(name), args))
    return Rule(structure, tuple(uses), claim)
