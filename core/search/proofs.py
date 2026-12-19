"""Scoped, bottom-up proofs over finite boxes, independent of a search order."""
from dataclasses import dataclass
from fractions import Fraction
from math import ceil, floor

from core.math import Diagnostic, SEMANTICS, canonical, fields, identity
from .boxes import Ledger, MAX_NODES
from .intervals import Interval, enclose

SCHEMA = "orproof.region-proof.v1"


def scope(instance, goal):
    if goal not in ("one", "all"):
        raise Diagnostic("E_GOAL", "/goal", ["one", "all"], goal)
    return dict(problem=instance.problem.id, instance=instance.id, semantics=SEMANTICS,
                direction=instance.problem.direction, goal=goal,
                normalization="identity" if instance.problem.direction == "minimize" else "negate")


def bundle(instance, steps, root, *, goal="one", close=False):
    return dict(schema=SCHEMA, scope=scope(instance, goal), steps=steps, root=root, close=close)


@dataclass(frozen=True)
class Fact:
    box: tuple
    dual: object  # In the original objective direction. None means proved empty.
    settled: bool = False  # Every point accounted for, or cut under this goal.
    point: object = None


def _paired_average(layout, box, variable, path):
    """Bound max(sum a, sum b) below or min(sum a, sum b) above.

    For each i, split only the ith coordinate of the nominated vector, enclose
    a[i]+b[i] on each slice, then sum valid bounds. No independence assumed.
    """
    p = layout.instance.problem
    minimize = p.direction == "minimize"
    term = p.objective
    if term.op != ("max" if minimize else "min") or any(t.op != "sum" for t in term.args):
        raise Diagnostic("E_BOUND", path, "two sums under max for min or min for max", term.op)
    left, right = term.args
    env = layout.constants.copy()
    env.update(layout.unpack(tuple(Interval(*pair) for pair in box)))
    if type(variable) is not str or not any(k == variable and v for k, _, _, v in layout.slots):
        raise Diagnostic("E_BOUND", path, "vector decision", variable)
    original = env[variable]
    for arg in (left, right):
        count = enclose(arg.args[0], env, layout.spend).constant(path)
        if count != len(original):
            raise Diagnostic("E_DIMENSION", path, len(original), count)
    total = 0
    env[variable] = list(original)
    for i, cell in enumerate(original):
        layout.spend(cell.hi - cell.lo + 1)
        bound = None
        for v in range(cell.lo, cell.hi + 1):
            env[variable][i] = Interval(v, v)
            a, b = (enclose(t.args[1], env, layout.spend, (Interval(i, i),)) for t in term.args)
            side = a.lo + b.lo if minimize else a.hi + b.hi
            bound = side if bound is None else (min if minimize else max)(bound, side)
        env[variable][i] = cell
        total += bound
    half = Fraction(total, 2)
    return half if term.kind == "Rat" else (ceil if minimize else floor)(half)


class _Checker:
    def __init__(self, instance, goal):
        self.ledger = Ledger(instance)
        self.instance = instance
        self.goal = goal
        self.facts = []
        self.trace = []
        self.witnesses = {}
        self.best = None
        self.better = min if self.ledger.minimize else max
        self.stronger = max if self.ledger.minimize else min

    def box(self, raw, path):
        root = self.ledger.root.box
        self.ledger.spend(len(root) + 1)
        if type(raw) is not list or len(raw) != len(root):
            raise Diagnostic("E_REGION", path, len(root), "wrong number of axes")
        for i, (pair, (lo, hi)) in enumerate(zip(raw, root)):
            if (type(pair) is not list or len(pair) != 2 or any(type(x) is not int for x in pair)
                    or not lo <= pair[0] <= pair[1] <= hi):
                raise Diagnostic("E_REGION", f"{path}/{i}", [lo, hi], pair)
        return tuple(map(tuple, raw))

    def ref(self, index, path):
        if type(index) is not int or not 0 <= index < len(self.facts):
            raise Diagnostic("E_REFERENCE", path, "prior fact", index)
        return self.facts[index]

    def point(self, point, path):
        self.ledger.spend(len(self.ledger.root.box) + 1)
        evaluation = self.instance.evaluate(point)
        if not evaluation.feasible:
            raise Diagnostic("E_FEASIBILITY", path, "feasible original decision", point)
        values = []
        for name, _, _, vector in self.ledger.layout.slots:
            values.extend(point[name] if vector else [point[name]])
        box = tuple((v, v) for v in values)
        dual, excluded = self.ledger.layout.bounds(box)
        if excluded or dual != evaluation.objective:
            raise Diagnostic("E_CONFLICT", path, "agreement with original objective and constraints", point)
        candidate = {k: canonical(v) for k, v in point.items()}
        if self.best is None or self.better(self.best, dual) != self.best:
            self.best = dual
            self.witnesses.clear()
        if dual == self.best:
            self.witnesses[tuple(values)] = candidate
        return Fact(box, dual, True, candidate)

    def cover(self, box, axis, refs, path):
        if type(axis) is not int or not 0 <= axis < len(box):
            raise Diagnostic("E_INDEX", path + "/axis", len(box), axis)
        if type(refs) is not list or len(refs) < 2:
            raise Diagnostic("E_COVERAGE", path, "partition into at least two children", refs)
        self.ledger.spend(len(refs) * (len(box) + 1))
        children = [self.ref(r, path + "/children") for r in refs]
        start, end = box[axis]
        for child in sorted(children, key=lambda f: f.box[axis]):
            lo, hi = child.box[axis]
            if (lo < box[axis][0] or hi > end or child.box == box
                    or child.box != box[:axis] + ((lo, hi),) + box[axis+1:]):
                raise Diagnostic("E_COVERAGE", path, "proper slices of this parent", child.box)
            if lo > start or (self.goal == "all" and lo != start):
                raise Diagnostic("E_COVERAGE", path, "no gaps, disjoint when enumerating", child.box)
            start = max(start, hi + 1)
        if start != end + 1:
            raise Diagnostic("E_COVERAGE", path, end + 1, start)
        dual = self.better((c.dual for c in children if c.dual is not None), default=None)
        return Fact(box, dual, all(c.settled for c in children))

    def derive(self, row, path):
        rule = row.get("rule") if type(row) is dict else None
        keys = {"interval": ("box",), "empty": ("box",), "point": ("point",),
                "average": ("box", "variable"), "restrict": ("source", "box"),
                "cover": ("box", "axis", "children"), "tighten": ("left", "right"),
                "prune": ("bound", "incumbent")}
        if type(rule) is not str or rule not in keys:
            raise Diagnostic("E_RULE", path, list(keys), rule)
        fields(row, path, ("rule", *keys[rule]))
        if "box" in row:
            box = self.box(row["box"], path + "/box")
        if rule == "point":
            return self.point(row["point"], path)
        if rule in ("interval", "empty"):
            dual, excluded = self.ledger.layout.bounds(box)
            if excluded:
                return Fact(box, None, True)
            if rule == "empty":
                raise Diagnostic("E_EMPTY", path, "constraint excluding whole box", box)
            return Fact(box, dual)
        if rule == "average":
            return Fact(box, _paired_average(self.ledger.layout, box, row["variable"], path))
        if rule == "cover":
            return self.cover(box, row["axis"], row["children"], path)
        if rule == "restrict":
            source = self.ref(row["source"], path)
            if not all(a <= c <= d <= b for (a, b), (c, d) in zip(source.box, box)):
                raise Diagnostic("E_REGION", path, "subset of source", box)
            return Fact(box, source.dual, source.settled)
        if rule == "tighten":
            a, b = (self.ref(row[k], path) for k in ("left", "right"))
            if a.box != b.box:
                raise Diagnostic("E_REGION", path, a.box, b.box)
            dual = None if a.dual is None or b.dual is None else self.stronger(a.dual, b.dual)
            return Fact(a.box, dual, a.settled or b.settled)
        bound = self.ref(row["bound"], path)
        witness = self.ref(row["incumbent"], path)
        if (witness.point is None or bound.dual is None or
                self.better(bound.dual, witness.dual) != witness.dual or
                self.goal == "all" and bound.dual == witness.dual):
            raise Diagnostic("E_PRUNE", path, "checked bound vs feasible value, strict for all",
                             [canonical(bound.dual), canonical(witness.dual)])
        return Fact(bound.box, bound.dual, True)

    def add(self, row):
        i = len(self.facts)
        path = f"/steps/{i}"
        fact = self.derive(row, path)
        self.ledger.spend(len(fact.box) + 1)
        self.facts.append(fact)
        self.trace.append(dict(index=i, rule=row["rule"], region=identity("box.v1", [self.ledger.instance_id, fact.box]),
                               dual=canonical(fact.dual), empty=fact.dual is None, settled=fact.settled,
                               incumbent=canonical(self.best)))

    def result(self, root, close):
        fact = self.ref(root, "/root")
        if fact.box != self.ledger.root.box:
            raise Diagnostic("E_REGION", "/root", self.ledger.root.box, fact.box)
        dual, best = fact.dual, self.best
        if best is not None and (dual is None or self.better(dual, best) != dual):
            raise Diagnostic("E_CONFLICT", "/root", "consistent bounds", [canonical(dual), canonical(best)])
        conclusion = ("infeasible" if dual is None else "unknown" if best is None else
                      "optimal" if dual == best else "feasible")
        complete = conclusion in ("optimal", "infeasible") and (self.goal == "one" or fact.settled)
        if close and not complete:
            raise Diagnostic("E_COVERAGE", "/close", "closed proof for " + self.goal, conclusion)
        lo, hi = (dual, best) if self.ledger.minimize else (best, dual)
        points = list(self.witnesses.values())
        return dict(status="instance_checked", conclusion=conclusion, complete=complete,
                    bounds=dict(lower=canonical(lo), upper=canonical(hi)),
                    point=points[0] if points else None,
                    optima=points if self.goal == "all" and complete else None,
                    trace=self.trace, trust="python_exact", program_theorem="open")


def replay(instance, proof, *, goal="one"):
    """Only the host chooses the instance and whether ties must be enumerated."""
    fields(proof, "", ("schema", "scope", "steps", "root", "close"))
    expected = scope(instance, goal)
    if proof["schema"] != SCHEMA or proof["scope"] != expected:
        raise Diagnostic("E_SCOPE", "/scope", expected, proof["scope"])
    if type(proof["close"]) is not bool:
        raise Diagnostic("E_TYPE", "/close", "boolean", proof["close"])
    steps = proof["steps"]
    if type(steps) is not list or not 0 < len(steps) <= MAX_NODES:
        raise Diagnostic("E_BUDGET", "/steps", [1, MAX_NODES], "invalid step list")
    checker = _Checker(instance, goal)
    for row in steps:
        checker.add(row)
    return dict(checker.result(proof["root"], proof["close"]), scope=expected,
                certificate_id=identity(SCHEMA, proof))
