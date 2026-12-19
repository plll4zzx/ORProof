"""Typed transformations specialized to a host instance and closed integer boxes."""
from dataclasses import dataclass
from fractions import Fraction

from core.math import Diagnostic, Term, Vector, canonical, elaborate, fields, identity, require_kind, scalar
from core.problem import Instance, declare
from core.search.intervals import Layout
from core.search.boxes import MAX_WORK

SCHEMA = "orproof.transform-chain.v1"


def _symbols(decls, prefix):
    return {prefix+d.name: d.kind for d in decls}


def environment(source, target=None, x=None, y=None):
    env = {"src_"+k: v for k, v in source.parameters}
    if target is not None:
        env.update({"dst_"+k: v for k, v in target.parameters})
    for prefix, obj in (("src_", x), ("dst_", y)):
        if obj is not None:
            env.update({prefix+k: v for k, v in obj.items()})
    return env


@dataclass(frozen=True)
class Endpoint:
    instance: Instance
    unit: str
    box: tuple

    @classmethod
    def bind(cls, instance, unit, box, path):
        if type(unit) is not str or not unit.strip():
            raise Diagnostic("E_UNIT", path+"/unit", "nonempty cost unit", unit)

        def spend(size):
            if size > MAX_WORK:
                raise Diagnostic("E_BUDGET", path, MAX_WORK, size)

        layout = Layout(instance, spend)
        region = layout.root if box is None else layout.check_box(box, path+"/box")
        return cls(instance, unit, region)

    @property
    def sign(self):
        return 1 if self.instance.problem.direction == "minimize" else -1

    def record(self):
        return dict(problem=self.instance.problem.id, instance=self.instance.id, unit=self.unit,
                    direction=self.instance.problem.direction, box=canonical(self.box))

    @property
    def id(self):
        return identity("endpoint.v1", self.record())

    def evaluate(self, point):
        result = self.instance.evaluate(point)
        values = []
        for d in self.instance.problem.decisions:
            values.extend(point[d.name] if isinstance(d.kind, Vector) else [point[d.name]])
        if not result.feasible or any(not a <= x <= b for x, (a, b) in zip(values, self.box)):
            return None
        return self.sign * result.objective

    def unpack(self, values):
        return Layout(self.instance, lambda _: None).unpack(values)


@dataclass(frozen=True)
class Affine:
    scale: Fraction
    offset: Fraction

    @classmethod
    def read(cls, raw, path):
        fields(raw, path, ("scale", "offset"))
        a = scalar("Rat", raw["scale"], path+"/scale")
        if a < 0:
            raise Diagnostic("E_SIGN", path+"/scale", "nonnegative", raw["scale"])
        return cls(a, scalar("Rat", raw["offset"], path+"/offset"))

    def __call__(self, value):
        return self.scale*value + self.offset

    def after(self, inner):
        return Affine(self.scale*inner.scale, self(inner.offset))

    def record(self):
        return dict(scale=canonical(self.scale), offset=canonical(self.offset))


ONE = Affine(Fraction(1), Fraction(0))


@dataclass(frozen=True)
class Assignment:
    name: str
    term: Term
    count: int = None

    def evaluate(self, env):
        if self.count is None:
            return self.term.evaluate(env)
        return tuple(self.term.evaluate(env, (j,)) for j in range(self.count))


def _map(raw, outputs, symbols, path, sizes=None, inputs=None):
    fields(raw, path, (d.name for d in outputs))
    entries = []
    for d in outputs:
        loc, value = path+"/"+d.name, raw[d.name]
        count = None
        if type(value) is list and value and value[0] == "tabulate":
            if (not isinstance(d.kind, Vector) or sizes is None or len(value) != 3
                    or type(value[1]) is not str or not value[1].isidentifier()):
                raise Diagnostic("E_MAP", loc, "tabulate over a decision vector", value)
            term = elaborate(value[2], symbols, loc+"/2", (value[1],))
            count = d.kind.size if type(d.kind.size) is int else sizes[d.kind.size]
            expected = d.kind.element
        else:
            term = elaborate(value, symbols, loc)
            expected = d.kind
        actual = term.kind
        if isinstance(expected, Vector) and isinstance(actual, Vector):
            if sizes is not None:
                width = expected.size if isinstance(expected.size, int) else sizes[expected.size]
                length = actual.size if isinstance(actual.size, int) else inputs[term.value[:4]+actual.size]
                if length != width:
                    raise Diagnostic("E_DIMENSION", loc, width, length)
            actual, expected = actual.element, expected.element
        allowed = {"Rat": ("Rat", "Int", "Nat"), "Int": ("Int", "Nat"), "Nat": ("Int", "Nat")}
        if actual not in allowed.get(expected, (expected,)):
            raise Diagnostic("E_TYPE", loc, str(d.kind), str(term.kind))
        entries.append(Assignment(d.name, term, count))
    return tuple(entries)


def apply_map(entries, env):
    return {entry.name: entry.evaluate(env) for entry in entries}


@dataclass(frozen=True)
class Rule:
    mapping: tuple
    cost: Affine

    @classmethod
    def read(cls, raw, endpoint, symbols, path, inputs, *, allow_relation=False):
        if raw is None:
            return None
        fields(raw, path, ("map", "cost"))
        mapping = None
        if raw["map"] is not None or not allow_relation:
            p = endpoint.instance
            mapping = _map(raw["map"], p.problem.decisions, symbols, path+"/map", dict(p.parameters), inputs)
        return cls(mapping, Affine.read(raw["cost"], path+"/cost"))


@dataclass(frozen=True)
class Transform:
    source: Endpoint
    target: Endpoint
    requires: tuple
    input_map: tuple
    relation: Term
    forward: Rule
    recovery: Rule
    id: str

    @classmethod
    def bind(cls, instance, target_problem, spec, path="/transform"):
        fields(spec, path, ("source", "target", "requires", "input_map", "relation", "forward", "recovery"))
        for side in ("source", "target"):
            fields(spec[side], path+"/"+side, ("problem", "unit", "box"))
        src, dst = spec["source"], spec["target"]
        source = Endpoint.bind(instance, src["unit"], src["box"], path+"/source")
        symbols = _symbols(instance.problem.params, "src_")
        if type(spec["requires"]) is not list:
            raise Diagnostic("E_TYPE", path+"/requires", "list", type(spec["requires"]).__name__)
        guards = []
        for j, node in enumerate(spec["requires"]):
            guard = elaborate(node, symbols, f"{path}/requires/{j}")
            require_kind(guard, ("Bool",))
            if not guard.evaluate(environment(instance)):
                raise Diagnostic("E_PRECONDITION", guard.path, True, False)
            guards.append(guard)
        inputs = _map(spec["input_map"], target_problem.params, symbols, path+"/input_map")
        mapped = target_problem.bind(apply_map(inputs, environment(instance)))
        target = Endpoint.bind(mapped, dst["unit"], dst["box"], path+"/target")
        symbols.update(_symbols(target_problem.params, "dst_"))
        x = _symbols(instance.problem.decisions, "src_")
        y = _symbols(target_problem.decisions, "dst_")
        relation = elaborate(spec["relation"], {**symbols, **x, **y}, path+"/relation")
        require_kind(relation, ("Bool",))
        params = environment(instance, mapped)
        f = Rule.read(spec["forward"], target, {**symbols, **x}, path+"/forward", params, allow_relation=True)
        r = Rule.read(spec["recovery"], source, {**symbols, **y}, path+"/recovery", params)
        if not f and not r:
            raise Diagnostic("E_TRANSFER", path, "at least one transfer rule", None)
        return cls(source, target, tuple(guards), inputs, relation, f, r,
                   identity("transform.v1", [source.id, target.id, spec]))

    def env(self, x=None, y=None):
        return environment(self.source.instance, self.target.instance, x, y)


@dataclass(frozen=True)
class Chain:
    links: tuple

    def __post_init__(self):
        if not self.links:
            raise Diagnostic("E_CHAIN", "/links", "at least one transformation", 0)
        for j, (a, b) in enumerate(zip(self.links, self.links[1:])):
            if a.target.id != b.source.id:
                raise Diagnostic("E_SCOPE", f"/links/{j+1}/source", a.target.record(), b.source.record())

    @property
    def id(self):
        return identity(SCHEMA, [t.id for t in self.links])

    @property
    def endpoints(self):
        return (self.links[0].source, *(t.target for t in self.links))

    def compose(self, other):
        return Chain(self.links + other.links)

    def combined(self, direction):
        if direction not in ("forward", "recovery"):
            raise Diagnostic("E_RULE", "/direction", ["forward", "recovery"], direction)
        result = ONE
        for t in self.links:
            rule = getattr(t, direction)
            if not rule:
                return None
            result = result.after(rule.cost)
        return result

    def obligations(self, goal):
        src, dst = self.endpoints[0], self.endpoints[-1]
        dual, primal = ("lower", "upper") if src.sign == 1 else ("upper", "lower")
        f, r = self.combined("forward"), self.combined("recovery")
        needs = {dual: ("forward",), primal: ("recovery",), "feasible": ("recovery",),
                 "infeasible": ("forward",), "optimal": ("forward", "recovery"),
                 "equivalent": ("forward", "recovery"), "loss": ("forward", "recovery")}
        if goal not in needs:
            raise Diagnostic("E_GOAL", "/goal", list(needs), goal)
        if goal == "equivalent" and not (f == r == ONE and src.unit == dst.unit and src.sign == dst.sign):
            raise Diagnostic("E_TRANSFER", "/goal", "two unit-preserving identity cost rules", goal)
        if goal == "loss" and (not f or f.scale == 0):
            raise Diagnostic("E_TRANSFER", "/goal", "positive forward scale", goal)
        result = []
        for direction in needs[goal]:
            for i, t in enumerate(self.links):
                if not getattr(t, direction):
                    raise Diagnostic("E_TRANSFER", f"/links/{i}/{direction}", "available rule", goal)
                result.append(dict(transform=t.id, rule=direction))
        return result

    def plan(self, goal):
        """A sufficient proof path B_T and H_Q, with any remaining source check."""
        rules = self.obligations(goal)
        dst = self.endpoints[-1]
        requirements = []
        if goal == "infeasible":
            requirements.append("infeasible")
        elif goal != "equivalent":
            if any(r["rule"] == "forward" for r in rules):
                requirements.append("lower" if dst.sign == 1 else "upper")
            if any(r["rule"] == "recovery" for r in rules):
                requirements.append("point")
            if goal == "loss":
                requirements.append("loss")
        return dict(goal=goal, obligations=rules, target_requirements=requirements,
                    source_checks=["bounds_meet"] if goal == "optimal" else [])


def bind(instance, plan, *, unit="cost", box=None):
    fields(plan, "/plan", ("schema", "problems", "links"))
    if plan["schema"] != SCHEMA:
        raise Diagnostic("E_SCHEMA", "/plan/schema", SCHEMA, plan["schema"])
    if type(plan["problems"]) is not dict or "source" in plan["problems"]:
        raise Diagnostic("E_NAME", "/plan/problems", "target declarations only", "invalid")
    if type(plan["links"]) is not list or not plan["links"]:
        raise Diagnostic("E_CHAIN", "/plan/links", "nonempty list", "invalid")
    problems = {name: declare(spec) for name, spec in plan["problems"].items()}
    current, name = Endpoint.bind(instance, unit, box, "/host"), "source"
    problems[name] = instance.problem
    links = []
    for j, spec in enumerate(plan["links"]):
        path = f"/plan/links/{j}"
        if type(spec) is not dict or any(type(spec.get(k)) is not dict for k in ("source", "target")):
            raise Diagnostic("E_CHAIN", path, "source and target", "invalid")
        target = spec["target"].get("problem")
        if spec["source"].get("problem") != name or type(target) is not str or target not in problems:
            raise Diagnostic("E_CHAIN", path, [name, "declared target"], target)
        t = Transform.bind(current.instance, problems[target], spec, path)
        if t.source.id != current.id:
            raise Diagnostic("E_SCOPE", path+"/source", current.record(), t.source.record())
        current, name = t.target, target
        links.append(t)
    return Chain(tuple(links))
