"""Reify original fold names independently of the compiler's indexed Term trees."""
import json

from core.math import loads

AUDITS = ("ORProof.VectorTask.Named.slot", "ORProof.VectorTask.Named.correct",
          "ORProof.VectorTask.Named.preserve", "ORProof.VectorTask.Named.preserveBound",
          "reviewBinding", "reviewMeaning", "reviewBenchmark")
OPERATORS = {"+", "-", "*", "min", "max", "ceil_div", "<", "<=", "==", "and", "or"}


def _name(value):
    if type(value) is not str or not value.isidentifier():
        raise ValueError("expected a variable name")
    return json.dumps(value, ensure_ascii=False)


def expression(raw):
    if type(raw) in (int, bool):
        return f"(.lit ({int(raw)}))"
    if type(raw) is str:
        return f"(.var {_name(raw)})"
    if type(raw) is not list or not raw or type(raw[0]) is not str:
        raise ValueError("expected an integer vector expression")
    op = raw[0]
    if (op == "sum" and len(raw) == 4) or (op == "maximum" and len(raw) == 5):
        count, body = map(expression, raw[2:4])
        fallback = expression(0 if op == "sum" else raw[4])
        return f'(.fold "{op}" {_name(raw[1])} {count} {body} {fallback})'
    if op == "at" and len(raw) == 3:
        return f'(.get {_name(raw[1])} {expression(raw[2])})'
    if op not in OPERATORS or len(raw) != 3:
        raise ValueError("unsupported named expression")
    return f'(.binary ⟨"{op}", by decide⟩ {expression(raw[1])} {expression(raw[2])})'


def obligations(problem, contract):
    spec = loads(problem)
    goal, = loads(contract)["guarantees"]
    bound = "some "+expression(goal["bound"]) if "bound" in goal else "none"

    def rows(key):
        return "["+",".join(map(expression, spec[key]))+"]"

    return f"""
def originalNames : Named.Spec :=
  ⟨{rows("assumptions")}, {rows("constraints")}, {expression(spec["objective"])}, {bound}⟩
theorem reviewBinding : Named.Matches reviewed originalNames := ⟨rfl, rfl, rfl, rfl⟩
theorem reviewMeaning (p : ORProof.Semantics.Point) :
    evaluate reviewed p = Named.check reviewed originalNames p :=
  Named.preserve reviewBinding p
theorem reviewBenchmark (opt : Int) :
    lowerOrUpper reviewed opt = Named.benchmark reviewed originalNames opt :=
  Named.preserveBound reviewBinding opt
"""
