"""Rebuild an affine relaxation from a typed instance and a checked node box."""
from dataclasses import dataclass
from fractions import Fraction
from math import ceil, floor, lcm

from core.math import Diagnostic, canonical, fields, identity
from core.math.linear import Checked, LinearProgram, check
from .boxes import Ledger

SCHEMA = "orproof.affine-relaxation.v1"


@dataclass(frozen=True)
class Affine:
    coefficients: tuple
    constant: Fraction

    def scale(self, k):
        return Affine(tuple(k * v for v in self.coefficients), k * self.constant)

    def add(self, other):
        return Affine(tuple(a + b for a, b in zip(self.coefficients, other.coefficients)),
                      self.constant + other.constant)


class _Compile:
    """x = lower + z. Coordinates and selected input values follow the host layout."""
    def __init__(self, layout, box):
        self.size = len(box)
        self.spend = layout.spend
        self.spend(1 + self.size * self.size)
        self.params = dict(layout.instance.parameters)
        self.zero = (Fraction(0),) * self.size
        self.columns = []
        coordinates = []
        for name, start, count, vector in layout.slots:
            for j in range(count):
                axis = start + j
                lo, hi = box[axis]
                self.columns.append(dict(name=name, index=j if vector else None, shift=lo, width=hi-lo))
                coordinates.append(Affine(self.unit(axis), Fraction(lo)))
        self.variables = layout.unpack(coordinates)
        self.rows = []
        self.origins = []

    def unit(self, i):
        return self.zero[:i] + (Fraction(1),) + self.zero[i+1:]

    def constant(self, x):
        return Affine(self.zero, Fraction(x))

    def number(self, term, bound=()):
        self.spend(1 + self.size)
        op, args = term.op, term.args
        if op in ("local", "literal"):
            return self.constant(term.evaluate(self.params, bound))
        if op == "global":
            if term.value in self.variables:
                return self.variables[term.value]
            return self.constant(self.params[term.value])
        if op == "at":
            index = self.static(args[1], bound)
            name = args[0].value
            vector = self.variables[name] if name in self.variables else self.params[name]
            if not 0 <= index < len(vector):
                raise Diagnostic("E_INDEX", term.path, len(vector), index)
            return vector[index] if name in self.variables else self.constant(vector[index])
        if op == "sum":
            result = self.constant(0)
            for j in range(self.static(args[0], bound)):
                result = result.add(self.number(args[1], (j, *bound)))
            return result
        if op in ("+", "-", "*"):
            a, b = (self.number(t, bound) for t in args)
            if op == "+":
                return a.add(b)
            if op == "-":
                return a.add(b.scale(-1))
            if not any(a.coefficients):
                return b.scale(a.constant)
            if not any(b.coefficients):
                return a.scale(b.constant)
        raise Diagnostic("E_AFFINE", term.path, "affine expression with static indices", op)

    def static(self, term, bound):
        try:
            return term.evaluate(self.params, bound)
        except Diagnostic as exc:
            if exc.code != "E_UNBOUND":
                raise
            raise Diagnostic("E_AFFINE", term.path, "static extent or index", "decision dependent") from exc

    def row(self, expression, path, rule):
        self.spend(1 + self.size)
        self.rows.append(expression)
        self.origins.append(dict(path=path, rule=rule))

    def predicate(self, term):
        if term.op == "and":
            for t in term.args:
                self.predicate(t)
            return
        if term.op not in ("<=", "<", "=="):
            raise Diagnostic("E_AFFINE", term.path, "affine comparison or conjunction", term.op)
        a, b = (self.number(t) for t in term.args)
        gap = b.add(a.scale(-1))
        if term.op == "<":
            # The original coordinates are integral. Clear denominators before tightening.
            scale = lcm(gap.constant.denominator, *(v.denominator for v in gap.coefficients))
            gap = gap.scale(scale).add(self.constant(-1))
        self.row(gap, term.path, term.op)
        if term.op == "==":
            self.row(gap.scale(-1), term.path, "reverse_equality")


@dataclass(frozen=True)
class Relaxation:
    lp: LinearProgram
    mapping: dict
    box: tuple
    sign: int
    integral: bool

    @property
    def id(self):
        return identity(SCHEMA, self.mapping)

    def step(self, witness):
        return dict(rule="relax", box=canonical(self.box), mapping=self.mapping, witness=witness)


def _derive(layout, box):
    instance = layout.instance
    p = instance.problem
    sign = 1 if p.direction == "minimize" else -1
    compiler = _Compile(layout, box)
    cost = compiler.number(p.objective).scale(sign)
    for term in p.constraints:
        compiler.predicate(term)
    for i, (lo, hi) in enumerate(box):
        row = Affine(compiler.unit(i), Fraction(lo-hi)).scale(-1)
        compiler.row(row, f"/box/{i}/1", "upper")
    lp = LinearProgram(tuple(r.coefficients for r in compiler.rows), tuple(-r.constant for r in compiler.rows),
                       cost.coefficients, cost.constant)
    integral = p.objective.kind in ("Nat", "Int")
    mapping = dict(schema=SCHEMA, problem=p.id, instance=instance.id,
                   region=identity("box.v1", [instance.id, box]), direction=p.direction, sign=sign,
                   columns=compiler.columns, rows=compiler.origins, lp=lp.record(), integral=integral)
    return Relaxation(lp, mapping, box, sign, integral)


def derive(instance, box=None):
    layout = Ledger(instance).layout
    return _derive(layout, layout.root if box is None else layout.check_box(box, "/box"))


@dataclass(frozen=True)
class Transfer:
    model: Relaxation
    checked: Checked
    raw: Fraction
    bound: object

    def record(self):
        return dict(mapping=self.model.id, lp=self.checked.record(), original=canonical(self.raw),
                    rounding=("none" if not self.model.integral else "ceil" if self.model.sign > 0 else "floor"),
                    bound=canonical(self.bound))


def verify_mapping(layout, box, mapping, witness, path="/relax"):
    model = _derive(layout, box)
    fields(mapping, path + "/mapping", model.mapping)
    for key, value in model.mapping.items():
        if identity("mapping-field", mapping[key]) != identity("mapping-field", value):
            raise Diagnostic("E_MAPPING", path + "/mapping/" + key, "derived from host and region", "mismatch")
    checked = check(model.lp, witness, need_dual=True, path=path + "/witness")
    raw = model.sign * checked.lower
    bound = raw
    if model.integral:
        bound = (ceil if model.sign > 0 else floor)(raw)
    return Transfer(model, checked, raw, bound)


def verify_step(instance, step):
    fields(step, "/relax", ("rule", "box", "mapping", "witness"))
    if step["rule"] != "relax":
        raise Diagnostic("E_RULE", "/relax/rule", "relax", step["rule"])
    layout = Ledger(instance).layout
    box = layout.check_box(step["box"], "/relax/box")
    return verify_mapping(layout, box, step["mapping"], step["witness"])
