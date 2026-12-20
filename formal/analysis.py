"""Specialize finite decision terms to Lean. Rationals use positive static denominators."""
from dataclasses import dataclass
from fractions import Fraction
from math import lcm

from core.analysis import replay_class_lower
from core.math import Diagnostic, Vector, scalar
from .kernel import ROOT, audited_module, build, check_module, digest


@dataclass(frozen=True)
class Number:
    numerator: str
    denominator: int = 1

    def scaled(self, unit):
        if unit % self.denominator:
            raise ValueError("nonintegral scale")
        factor = unit // self.denominator
        return self.numerator if factor == 1 else f"({factor} * {self.numerator})"


def _literal(value):
    q = Fraction(value)
    return Number(f"({q.numerator} : Int)", q.denominator)


def _binary(op, a, b):
    if op == "*":
        return Number(f"({a.numerator} * {b.numerator})", a.denominator * b.denominator)
    unit = lcm(a.denominator, b.denominator)
    x, y = a.scaled(unit), b.scaled(unit)
    if op in ("min", "max"):
        return Number(f"({op} {x} {y})", unit)
    if op in ("+", "-"):
        return Number(f"({x} {op} {y})", unit)
    relation = {"==": "=", "<=": "≤", "<": "<"}[op]
    return f"(decide ({x} {relation} {y}))"


class Encoder:
    """Lower operations structurally. A dynamic index requires a separate proof."""
    def __init__(self, instance, witness):
        self.params = dict(instance.parameters)
        self.variables, self.binders, self.witness = {}, [], []
        for decl in instance.problem.decisions:
            vector = isinstance(decl.kind, Vector)
            size = decl.kind.size if vector else 1
            if isinstance(size, str):
                size = self.params[size]
            if size + len(self.binders) > 64:
                raise Diagnostic("E_BUDGET", "/decisions", "at most 64 scalar slots", size)
            lo, hi = decl.domain
            slots = []
            values = witness[decl.name] if vector else [witness[decl.name]]
            for i in range(size):
                name = f"x{len(self.binders)}"
                self.binders.append(f"({name} : Fin {hi - lo + 1})")
                self.witness.append(f"⟨{values[i] - lo}, by decide⟩")
                slots.append(Number(f"(({lo} : Int) + ({name}.val : Int))"))
            self.variables[decl.name] = tuple(slots) if vector else slots[0]
        self.remaining = 4096

    def static(self, term, bound):
        try:
            return term.evaluate(self.params, bound)
        except Diagnostic as exc:
            if exc.code != "E_UNBOUND":
                raise
            raise Diagnostic("E_ENCODING", term.path, "static index, extent or divisor", exc.actual) from exc

    def emit(self, term, bound=()):
        self.remaining -= 1
        if self.remaining < 0:
            raise Diagnostic("E_BUDGET", term.path, "4096 expanded terms", "exceeded")
        op, args = term.op, term.args
        if op in ("literal", "local", "global"):
            if op == "global" and term.value in self.variables:
                return self.variables[term.value]
            value = self.static(term, bound)
            if type(value) is bool:
                return "true" if value else "false"
            return _literal(value)
        if op == "at":
            if args[0].value not in self.variables:
                return _literal(self.static(term, bound))
            index = self.static(args[1], bound)
            vector = self.variables[args[0].value]
            if not 0 <= index < len(vector):
                raise Diagnostic("E_INDEX", term.path, len(vector), index)
            return vector[index]
        if op in ("sum", "maximum"):
            n = self.static(args[0], bound)
            if n == 0:
                return _literal(0) if op == "sum" else self.emit(args[2], bound)
            result = self.emit(args[1], (0, *bound))
            for i in range(1, n):
                item = self.emit(args[1], (i, *bound))
                result = _binary("+" if op == "sum" else "max", result, item)
            return result
        a = self.emit(args[0], bound)
        if op == "ceil_div":
            divisor = self.static(args[1], bound)
            if not divisor:
                raise Diagnostic("E_ZERO", args[1].path, "positive divisor", 0)
            return Number(f"(({a.numerator} + {divisor - 1}) / {divisor})")
        b = self.emit(args[1], bound)
        if op in ("and", "or"):
            return f"({a} {'&&' if op == 'and' else '||'} {b})"
        return _binary(op, a, b)


def _rat(value):
    return scalar("Rat", value, "/certificate")


def render(task, instance, certificate):
    """Only called after reconstructing the host certificate in verify_floor."""
    row = certificate["comparison"]
    enc = Encoder(instance, row["witness"])
    problem = instance.problem
    conditions = [enc.emit(term) for term in (*problem.assumptions, *problem.constraints)]
    test = " && ".join(conditions) or "true"
    cost = enc.emit(problem.objective)
    best = _rat(row["optimum"])
    bound = task.guarantee.bound
    benchmark = enc.emit(bound) if bound is not None else _literal(best)
    value = _rat(row["benchmark"])
    scale = lcm(cost.denominator, best.denominator, benchmark.denominator, value.denominator)
    opt, base = int(best * scale), int(value * scale)
    binders = " ".join(enc.binders)
    arguments = " ".join(f"x{i}" for i in range(len(enc.binders)))
    witness = " ".join(enc.witness)
    universal = f"∀ {binders}, " if binders else ""
    obj = f"(cost {arguments})"
    minimize = problem.direction == "minimize"
    optimal = f"{opt} ≤ {obj}" if minimize else f"{obj} ≤ {opt}"
    legal = f"{base} ≤ {opt}" if minimize else f"{opt} ≤ {base}"
    guarantee = f"den * {obj} ≤ num * {base}" if minimize else f"den * {base} ≤ num * {obj}"
    if certificate["lower"] == "no_finite_ratio":
        conclusion = "False"
    else:
        lower = _rat(certificate["lower"])
        conclusion = f"{lower.numerator} * den ≤ {lower.denominator} * num"
    multiplier = "den" if minimize else "num"
    chain = "scaled hq" if minimize else "hq scaled"
    source = f"""import ORProof.Audit
import Std
set_option maxHeartbeats 2000000
def feasible {binders} : Bool := {test}
def cost {binders} : Int := {cost.scaled(scale)}
theorem checkedReference : {benchmark.scaled(scale)} = {base} ∧ 0 ≤ ({base} : Int) ∧ ({legal} : Prop) := by decide
theorem checkedWitness : feasible {witness} = true ∧ cost {witness} = {opt} := by decide
theorem checkedOptimum : {universal}feasible {arguments} = true → 0 ≤ {obj} ∧ {optimal} := by decide

theorem checkedFloor {binders} (num den : Int) (positive : 0 < den) (factor : den ≤ num)
    (hf : feasible {arguments} = true) (hq : {guarantee}) : {conclusion} := by
  have best := (checkedOptimum {arguments} hf).2
  have scaled := Int.mul_le_mul_of_nonneg_left best (show 0 ≤ {multiplier} by omega)
  have necessary := Int.le_trans {chain}
  omega
"""
    names = ("checkedReference", "checkedWitness", "checkedOptimum", "checkedFloor")
    return source + "".join(f"run_cmd ORProof.audit `{name}\n" for name in names), names, scale


def verify_floor(task, instance, certificate, *, limit=100000):
    result = replay_class_lower(task, instance, certificate, limit=limit)
    if "certificate" not in result:
        return result
    source, names, scale = render(task, instance, result["certificate"])
    version = build(ROOT)
    status, axioms, log = audited_module(ROOT, source, names, backend=check_module)
    return dict(result, status="kernel_lower_checked" if status == "accepted" else status,
                kernel=dict(target_source=source, target_sha256=digest(source), toolchain=version,
                            axioms=axioms, scale=scale, encoding="trusted", implementation="open",
                            log="" if status == "accepted" else log))
