"""Guarded domain obligations for typed model terms and finite task instances."""
from dataclasses import dataclass
from typing import Tuple

from core.math import Diagnostic, Term, identity
from core.problem.domain import decision_domain

SCHEMA = "orproof.model-domains.v1"


@dataclass(frozen=True)
class Obligation:
    # Frames are interpreted outermost first. Only "each" extends lexical scope.
    context: Tuple[Tuple[str, Term], ...]
    term: Term

    def record(self):
        t = self.term
        rule = {"at": "index", "ceil_div": "positive_divisor",
                "sum": "natural_extent", "maximum": "natural_extent"}[t.op]
        arg = t.args[0] if t.op in ("sum", "maximum") else t.args[1]
        row = dict(rule=rule, path=arg.path, term=t.id, argument=arg.id,
                   context=[dict(when=k, term=x.id, path=x.path) for k, x in self.context])
        if t.op == "at":
            row.update(vector=t.args[0].id, size=t.args[0].kind.size)
        if t.op == "sum":
            row.update(empty="zero")
        if t.op == "maximum":
            row.update(empty="default", default=t.args[2].id)
        return row

    def check(self, env, observe):
        """Return the number of reached bindings. Fail at the offending argument."""
        def visit(depth, bound):
            if depth < len(self.context):
                kind, guard = self.context[depth]
                value = guard.evaluate(env, bound, observe)
                if kind == "each":
                    return sum(visit(depth+1, (i, *bound)) for i in range(value))
                expected = {"true": True, "false": False, "empty": 0}[kind]
                return visit(depth+1, bound) if value == expected else 0

            t = self.term
            if t.op in ("sum", "maximum"):
                # The elaborator requires a Nat size and a typed maximum default.
                size = t.args[0]
                n = size.evaluate(env, bound, observe)
                if type(n) is not int or n < 0:
                    raise Diagnostic("E_RANGE", size.path, "Nat", n)
            else:
                arg = t.args[1]
                value = arg.evaluate(env, bound, observe)
                if t.op == "at":
                    vector = t.args[0].evaluate(env, bound, observe)
                    if not 0 <= value < len(vector):
                        raise Diagnostic("E_INDEX", arg.path, f"0 <= index < {len(vector)}", value)
                elif value <= 0:
                    raise Diagnostic("E_ZERO", arg.path, "positive divisor", value)
            return 1

        return visit(0, ())


def obligations(term, context=()):
    """Generate D(t) without inspecting any particular input or decision."""
    op, args = term.op, term.args
    if op in ("literal", "global", "local"):
        return
    yield from obligations(args[0], context)
    if op in ("and", "or"):
        when = "true" if op == "and" else "false"
        yield from obligations(args[1], context + ((when, args[0]),))
    elif op in ("sum", "maximum"):
        yield Obligation(context, term)
        yield from obligations(args[1], context + (("each", args[0]),))
        if op == "maximum":
            yield from obligations(args[2], context + (("empty", args[0]),))
    elif op in ("at", "ceil_div", "+", "-", "*", "min", "max", "<", "<=", "=="):
        yield from obligations(args[1], context)
        if op in ("at", "ceil_div"):
            yield Obligation(context, term)
    else:
        raise Diagnostic("E_CAPABILITY", term.path, "known domain rule", op)


def audit(compiled, *, limit=4096, work=1_000_000):
    """Check all declared decisions, including infeasible ones, for this instance only."""
    if compiled.projection:
        raise Diagnostic("E_CAPABILITY", "/transforms", "direct model", "projection")
    instance = compiled.instance
    contract = compiled.analysis.contract
    contract.require_instance(instance)
    model = instance.problem
    domain = decision_domain(instance, limit)
    if domain is None:
        raise Diagnostic("E_BUDGET", "/decisions", limit, "domain too large")
    if type(work) is not int or work < 1:
        raise Diagnostic("E_BUDGET", "/work", "positive integer", work)

    def observe(t, _):
        nonlocal work
        work -= 1
        if work < 0:
            raise Diagnostic("E_BUDGET", t.path, "bounded domain check", "exhausted")

    rows = []

    def collect(module, terms):
        checks = []
        for term in terms:
            for goal in obligations(term):
                row = dict(goal.record(), module=module, reached=0)
                rows.append(row)
                checks.append((goal, row))
        return checks

    def check(checks, env):
        for goal, row in checks:
            row["reached"] += goal.check(env, observe)

    params = dict(instance.parameters)
    check(collect("problem", model.assumptions), params)
    check(collect("contract", (g.bound for g in contract.guarantees if g.bound is not None)), params)
    checks = collect("problem", (*model.constraints, model.objective))
    count, points = domain
    visited = 0
    for point in points:
        check(checks, {**params, **point})
        visited += 1
    if visited != count:
        raise Diagnostic("E_COVERAGE", "/decisions", count, visited)
    result = dict(schema=SCHEMA, task_ref=compiled.task_ref, revision_ref=compiled.id,
                  instance_ref=instance.id, contract_ref=contract.id, decisions=count,
                  goals=rows, status="instance_checked", family="open")
    return dict(result, digest=identity(SCHEMA, result))
