"""The finite, fixed-decision profile. Lower into existing Term/Problem/Contract IR."""
from dataclasses import dataclass
from itertools import product
from math import prod
import re

from core.contracts import Contract, declare_contract
from core.math import Diagnostic, fields, identity, loads
from core.problem import declare
from core.replay_diff import first_difference


def require(ok, path, expected, got):
    if not ok:
        raise Diagnostic("E_CORRESPONDENCE", path, expected, got)


def read(raw):
    """Input envelope checked before either interpreting or compiling."""
    return _read(raw, exhaustive=True)


def _read(raw, *, exhaustive):
    require(type(raw) is bytes and len(raw) <= 65536, "/", "at most 64 KiB", "input")
    require(raw.isascii(), "/", "ASCII JSON", "non-ASCII")
    data = loads(raw.decode("ascii"))
    fields(data, "", ("schema", "unit", "quantifier", "coverage", "guarantee",
                      "variables", "scenarios", "direction", "objective", "constant"))
    for key, choices in dict(schema=["orproof.fixed.v1"], quantifier=["fixed_all"],
                             coverage=["complete"], guarantee=["optimal","feasible"],
                             direction=["minimize", "maximize"]).items():
        require(data[key] in choices, "/"+key, choices, data[key])

    def label(v, path):
        require(type(v) is str and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]{0,47}", v),
                path, "ASCII identifier", v)

    def number(v, path):
        require(type(v) is int and abs(v) <= 10**12, path, "bounded integer", v)

    def named(rows, key, keys, path, limit):
        require(type(rows) is list and 0 < len(rows) <= limit, path, f"1..{limit} entries", "size")
        seen = set()
        for i, row in enumerate(rows):
            pos = f"{path}/{i}"
            fields(row, pos, keys)
            name = row[key]
            label(name, pos+"/"+key)
            require(name not in seen, pos+"/"+key, "unique name", name)
            seen.add(name)
            yield pos, row

    label(data["unit"], "/unit")
    variables = data["variables"]
    for path, v in named(variables, "name", ("name","lo","hi"), "/variables", 12 if exhaustive else 64):
        number(v["lo"], path+"/lo")
        number(v["hi"], path+"/hi")
        require(v["lo"] <= v["hi"], path, "ordered bounds", v)
    size = prod(v["hi"]-v["lo"]+1 for v in variables)
    if exhaustive:
        require(size <= 4096, "/variables", "at most 4096 points", size)
    else:
        require(data["guarantee"] == "feasible", "/guarantee", "feasible", data["guarantee"])

    def vector(xs, path):
        require(type(xs) is list and len(xs)==len(variables), path, "one entry per variable", xs)
        for i, value in enumerate(xs):
            number(value, f"{path}/{i}")

    vector(data["objective"], "/objective")
    number(data["constant"], "/constant")
    count = 0
    for path, s in named(data["scenarios"], "name", ("name","rows"), "/scenarios", 64):
        for loc, row in named(s["rows"], "rule", ("rule","coefficients","sense","rhs"),
                              path+"/rows", 64):
            vector(row["coefficients"], loc+"/coefficients")
            number(row["rhs"], loc+"/rhs")
            require(row["sense"] in ("le","ge"), loc+"/sense", "le or ge", row["sense"])
            count += 1
    if exhaustive:
        require(count*size <= 65536, "/scenarios", "at most 65536 row evaluations", count*size)
    else:
        require(count*len(variables) <= 4096, "/scenarios", "at most 4096 coefficients", count*len(variables))
    return data


@dataclass(frozen=True)
class Fixed:
    contract: Contract
    order: tuple
    unit: str
    links: tuple

    @property
    def instance(self):
        return self.contract.instances[0]

    @property
    def id(self):
        return identity("fixed-ir.v1", [self.contract.id, self.order, self.unit, self.links])


def lower(raw):
    return _compile(read(raw))


def lower_witness(raw):
    """For non-enumerating correspondence and witness checks only."""
    return _compile(_read(raw, exhaustive=False))


def _compile(data):
    order = tuple(v["name"] for v in data["variables"])
    decisions = {v["name"]:dict(type="Int", domain=[v["lo"],v["hi"]]) for v in data["variables"]}

    def affine(coefs, offset=0):
        term = offset
        for a, name in zip(coefs, order):
            term = ["+", term, ["*", a, name]]
        return term

    terms, links = [], []
    for s in data["scenarios"]:
        for row in s["rows"]:
            lhs, rhs = affine(row["coefficients"]), row["rhs"]
            terms.append(["<=", lhs, rhs] if row["sense"]=="le" else ["<=", rhs, lhs])
        links.append((s["name"], tuple(row["rule"] for row in s["rows"])))
    model = declare(dict(schema="orproof.problem.v1", params={}, assumptions=[], decisions=decisions,
                         constraints=terms, direction=data["direction"],
                         objective=affine(data["objective"],data["constant"])))
    spec = dict(schema="orproof.contract.v1", scope="instance", actions="all", stop="decision" if data["guarantee"]=="optimal" else "solution",
                steps=None, guarantees=[dict(kind=data["guarantee"])])
    return Fixed(declare_contract(model, spec, (model.bind({}),)), order, data["unit"], tuple(links))


def reify(ir):
    """Invert the supported affine grammar from typed nodes, never from source text."""
    p = ir.instance.problem
    order = ir.order
    guarantee = ir.contract.guarantees[0].kind
    require(guarantee in ("optimal","feasible"), "/guarantee", "fixed task", guarantee)
    expected = declare_contract(p, dict(schema="orproof.contract.v1", scope="instance", actions="all",
                                        stop="decision" if guarantee=="optimal" else "solution",
                                        steps=None, guarantees=[dict(kind=guarantee)]),
                                (ir.instance,))
    require(ir.contract == expected and not (p.params or p.assumptions), "/contract",
            "fixed instance contract", ir.contract.id)
    bounds = {d.name:d.domain for d in p.decisions if d.kind=="Int"}
    require(len(bounds)==len(order)==len(p.decisions) and set(bounds)==set(order),
            "/variables", "all named integer decisions", order)

    def literal(t):
        require(t.kind==("Nat" if type(t.value) is int and t.value>=0 else "Int") and not t.args,
                t.path,"scalar literal type",t.kind)
        require(t.op=="literal" and type(t.value) is int, t.path, "integer literal", t.op)
        return t.value

    def linear(t):
        out = []
        for key in reversed(order):
            require(t.op=="+" and t.kind=="Int" and len(t.args)==2, t.path, "affine addition", t.op)
            t, col = t.args
            require(col.op=="*" and col.kind=="Int" and len(col.args)==2 and
                    col.args[1].op=="global" and col.args[1].kind=="Int" and not col.args[1].args and col.args[1].value==key,
                    col.path, "coefficient times "+key, col.op)
            out.append(literal(col.args[0]))
        return out[::-1], literal(t)

    objective, constant = linear(p.objective)
    groups, index = [], 0
    for scenario, rules in ir.links:
        rows = []
        for rule in rules:
            require(index < len(p.constraints), "/constraints", "row for "+rule, index)
            t = p.constraints[index]
            index += 1
            require(t.op=="<=" and t.kind=="Bool" and len(t.args)==2, t.path, "typed non-strict comparison", t.op)
            a,b = t.args
            ge = a.op=="literal"
            coefficients, bias = linear(b if ge else a)
            require(bias==0, t.path, "zero row offset", bias)
            rows.append(dict(rule=rule, coefficients=coefficients, sense="ge" if ge else "le",
                             rhs=literal(a if ge else b)))
        groups.append(dict(name=scenario, rows=rows))
    require(index==len(p.constraints), "/constraints", "all rows linked", index)
    return dict(schema="orproof.fixed.v1", quantifier="fixed_all", coverage="complete",
                guarantee=guarantee, variables=[dict(name=k,lo=bounds[k][0],hi=bounds[k][1]) for k in order],
                scenarios=groups, direction=p.direction, unit=ir.unit, objective=objective, constant=constant)


def points(data):
    return product(*(range(v["lo"],v["hi"]+1) for v in data["variables"]))


def source_value(data, point):
    """Direct source semantics, independent of the Term evaluator and lowering."""
    def dot(values):
        return sum(a*b for a,b in zip(values,point))
    failed = []
    for scenario in data["scenarios"]:
        for row in scenario["rows"]:
            lhs = dot(row["coefficients"])
            rhs = row["rhs"]
            violated = lhs > rhs if row["sense"]=="le" else lhs < rhs
            if violated:
                failed.append(dict(scenario=scenario["name"],rule=row["rule"],lhs=lhs,
                                   sense=row["sense"],rhs=rhs))
    return failed, dot(data["objective"])+data["constant"]


HEADER = ("variables", "unit", "direction", "quantifier", "coverage", "guarantee")
BODY = ("scenarios", "objective", "constant")


class TranslationMismatch(Diagnostic):
    """Keep the numerical witness private. Locate the first discrepancy in two closed schemas."""

    def __init__(self, code, path, expected, actual, data, view):
        super().__init__(code, path, expected, actual)
        self.public = dict(code=code, path=path, redacted=True)
        for field in HEADER + BODY:
            difference = first_difference(data[field], view[field], (field,))
            if difference:
                parts, reason = difference
                # Both sides have fixed field names. Names supplied by users occur only as values.
                self.public.update(path="/"+"/".join(map(str, parts)), reason=reason)
                if field == "scenarios" and len(parts) >= 5 and parts[2] == "rows":
                    i, j = parts[1], parts[3]
                    index = sum(len(s["rows"]) for s in view["scenarios"][:i]) + j
                    self.public["target"] = f"/constraints/{index}"
                    if parts[4] == "sense":
                        self.public["relation"] = "reversed"
                break


def inspect(raw, ir):
    data = read(raw)
    view = reify(ir)
    for k in HEADER:
        if data[k] != view[k]:
            raise TranslationMismatch("E_CORRESPONDENCE", "/"+k, data[k], view[k], data, view)
    count = feasible = 0
    mismatch = None
    single = {s["name"]:0 for s in data["scenarios"]}
    best = None
    for p in points(data):
        count += 1
        point = dict(zip(ir.order,p))
        failed, cost = source_value(data,p)
        result = ir.instance.evaluate(point)
        violations = {v["scenario"] for v in failed}
        for name in single:
            single[name] += name not in violations
        if (not failed)!=result.feasible or cost!=result.objective:
            # Prefer a falsely accepted decision with the strongest claimed objective.
            score = (not result.feasible, result.objective if data["direction"]=="minimize" else -result.objective)
            if mismatch is None or score < mismatch[0]:
                mismatch = score, (
                    "E_WITNESS", "/objective" if cost!=result.objective else "/scenarios",
                    dict(point=point,failed=failed,objective=cost),
                    dict(feasible=result.feasible,objective=result.objective))

        if not failed:
            feasible += 1
            if best is None or (cost < best["value"] if data["direction"]=="minimize" else cost > best["value"]):
                best = dict(point=list(p),value=cost)
    if mismatch:
        raise TranslationMismatch(*mismatch[1], data, view)
    # Equal cost and feasibility do not prove clause coverage, e.g. a redundant row.
    for k in BODY:
        if data[k]!=view[k]:
            raise TranslationMismatch("E_PROVENANCE", "/"+k, data[k], view[k], data, view)
    return dict(points=count, feasible=feasible, by_scenario=single, best=best)
