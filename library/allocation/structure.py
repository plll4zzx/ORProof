"""Recognize a unit-coefficient allocation matrix and audit every term of its score."""
from collections import Counter
from dataclasses import dataclass, replace

from core.formulations import Clause, Rule
from core.math import Diagnostic, Term, canonical, elaborate, fields, identity, scalar
from core.search.relaxation import derive
from .model import original


@dataclass(frozen=True)
class Opening:
    column: int
    amount: int
    rule: Rule

    @classmethod
    def read(cls, s, raw):
        fields(raw, "/opening", ("bucket", "amount", "unit", "rule"))
        if raw["bucket"] not in s.buckets:
            raise Diagnostic("E_LABEL", "/opening/bucket", s.buckets, raw["bucket"])
        if raw["unit"] != "CNY":
            raise Diagnostic("E_UNIT", "/opening/unit", "CNY", raw["unit"])
        rule = Rule.read("opening", raw["rule"])
        if rule.hardness != "objective":
            raise Diagnostic("E_RULE", "/opening/rule", "objective", rule.hardness)
        return cls(s.buckets.index(raw["bucket"]), scalar("Nat", raw["amount"], "/opening/amount"), rule)


def source(s, fee=None):
    root = original(s)
    if fee is None:
        return root
    n = len(s.buckets)
    p = root.instance.problem
    if not 0 <= fee.column < n or type(fee.amount) is not int or fee.amount < 0:
        raise Diagnostic("E_RANGE", "/opening", "known bucket and nonnegative fee", fee.amount)
    usage = ["sum", "i", len(s.orders), ["at", "x", ["+", ["*", "i", n], fee.column]]]
    charge = elaborate(["*", fee.amount, ["min", 1, usage]], {"x": p.decisions[0].kind}, "/objective/charge")
    cost = Term("+", "Nat", (p.objective, charge), path="/objective")
    model = replace(p, objective=cost)
    clause = Clause(fee.rule, (cost.path,), ("opening.bucket", "opening.amount", "opening.unit"))
    return replace(root, instance=replace(root.instance, problem=model), clauses=(*root.clauses, clause))


def analyze(s, root, fee=None):
    """Match row supports, constants and provenance, independently of row order.

    The order/resource axes come from the host. No equality of model names or
    sample objective values can discharge an unmatched constraint.
    """
    target = source(s, fee)
    p, template = root.instance.problem, target.instance.problem
    m, n = len(s.orders), len(s.buckets)
    width = m*n
    if (root.snapshot != s.id or root.instance.parameters != target.instance.parameters
            or p.params != template.params or p.assumptions or p.decisions != template.decisions
            or p.direction != "minimize" or root.clauses != target.clauses):
        raise Diagnostic("E_SCOPE", "/structure", "original axes, parameters, domains, rules and direction", root.id)
    cost = p.objective
    if fee is not None:
        if cost.op != "+" or cost.args[1] != template.objective.args[1]:
            raise Diagnostic("E_OBJECTIVE_MAP", "/opening", "fee times positive usage indicator", cost.id)
        cost = cost.args[0]
    linear = replace(root.instance, problem=replace(p, objective=cost))
    relaxation = derive(linear)
    lp = relaxation.lp
    if lp.offset or lp.costs != s.price*m:
        raise Diagnostic("E_OBJECTIVE_MAP", "/objective", "per-unit column costs", canonical(lp.costs))
    if root.secondary != target.secondary:
        raise Diagnostic("E_OBJECTIVE_MAP", "/secondary", "sum of positive deviations", "unmatched")
    if len({t.path for t in p.constraints}) != len(p.constraints):
        raise Diagnostic("E_TRACE", "/constraints", "distinct paths", "duplicate")
    expected = Counter()

    def expect(role, indices, sign, rhs):
        expected[(s.rules[role].key, tuple((i, sign) for i in indices), rhs)] += 1

    for i in range(m):
        for sign in (1, -1):
            expect(0, range(i*n, (i+1)*n), sign, sign*s.demand[i])
        for j in range(n):
            expect(2, [i*n+j], -1, -s.demand[i] if s.allowed(i, j) else 0)
            expect(3, [i*n+j], 1, s.locked[i][j])
    for j in range(n):
        expect(1, range(j, width, n), -1, -s.capacity[j])
        expect(4, range(j, width, n), -1, -(s.purchase_limits[j] or s.total))
    rules = {path: c.rule.key for c in root.clauses for path in c.original_terms}
    rows, unmatched, coefficients = [], [], []
    for row, b, meta in zip(lp.matrix, lp.rhs, relaxation.mapping["rows"]):
        if meta["rule"] == "upper":
            continue  # The domain check above covers the generated box.
        path = meta["path"]
        entries = tuple((j, a) for j, a in enumerate(row) if a)
        coefficients.extend(a for j, a in entries)
        item = (rules.get(path), entries, b)
        if expected[item] > 0:
            expected[item] -= 1
        else:
            unmatched.append(path)
        rows.append(dict(path=path, rule=rules.get(path), indices=[j for j, a in entries],
                         values=canonical([a for j, a in entries]), rhs=canonical(b)))
    missing = sum(expected.values())
    if unmatched or missing:
        raise Diagnostic("E_SUPPORT", "/constraints", "all assignment rows and no unhandled coupling",
                         dict(unmatched=unmatched, missing=missing))
    facts = [["conservation", root.id], ["resource_caps", root.id], ["route_bounds", root.id],
             ["deviation_cost", root.id], ["separable_prices", root.id]]
    if fee is None:
        facts.append(["linear_total", root.id])
    else:
        facts.extend([["activation", root.id, fee.column, fee.amount], ["nonnegative_fee", root.id]])
    return dict(root=root.id, facts=facts, variables=width, domain=canonical(p.decisions[0].domain),
                constraints=len(p.constraints), normalized=rows, unmatched=unmatched, nonzeros=len(coefficients),
                coefficient_range=canonical([min(coefficients), max(coefficients)]),
                objectives=[t.id for t in root.objectives], weight=s.total+1,
                matrix=identity("allocation.support", [rows, relaxation.box]),
                prices=canonical(lp.costs), fee=None if fee is None else dict(column=fee.column, amount=fee.amount))
