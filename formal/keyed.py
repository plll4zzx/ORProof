"""Instance translation proof for ordered finite numeric maps."""
from fractions import Fraction
import json

from core.finite import REPORT_SCHEMA, expand
from core.math import Diagnostic, Vector, canonical, identity
from core.problem import declare
from core.problem.domain import decision_domain
from core.wire import INTEGER_DIGITS, MODULE, limit
from formal import expected as obligations, kernel

AUDITS = ("ORProof.Semantics.coverage", "ORProof.Keyed.preserves", "alignedData",
          "decisionBox", "sameObservations", "pointwiseTranslation", "termTypes")
VISITS = ("ORProof.Keyed.present", "matchingVisits", "allReadsPresent")
DOMAINS = ("ORProof.Keyed.evalDomain", "ORProof.Keyed.observeDomain", "ORProof.Keyed.bothDomains",
           "reachedDomains")
LIBS = ("Keyed", "KeyedTypes", "KeyedDomain", "KeyedVisits", "Semantics", "Optimization", "Loop", "Transform", "Audit", "Expected")


def visit_rows(result):
    """Group the expansion in first-occurrence order. Never discard a differing copy."""
    counts = {g["path"]:g["reached"] for g in result["goals"] if g["rule"] == "index"}
    rows = {}
    if counts.keys() != result["reads"].keys():
        raise Diagnostic("E_EVIDENCE", "/reads", "exact index census", "different")
    for path, read in result["reads"].items():
        site = read["source"], read["map"], tuple(map(tuple, read["bindings"]))
        fixed, count = read["key"], counts[path]
        hits = read["observed"] if fixed is None else ([[fixed, count]] if count else [])
        entry = dict(path=site[0], field=site[1], bindings=[[x,[a,k]] for x,a,k in site[2]],
                     fixed=fixed, hits=hits)
        if type(count) is not int or count != sum(n for _,n in hits):
            raise Diagnostic("E_EVIDENCE", path, "histogram total", "different")
        row = rows.setdefault(site, dict(entry, copies=0))
        if any(row[k] != v for k,v in entry.items()):
            raise Diagnostic("E_EVIDENCE", path, "identical visits at every index copy", "different")
        row["copies"] += 1
    return list(rows.values())


def add_visits(module, rows):
    text = json.dumps(MODULE.encode(rows, "/visits").decode(), ensure_ascii=False)
    source = f"""def visitData : List Visit := readVisits {text}
theorem matchingVisits : visitTable src = some visitData := by decide +kernel
theorem allReadsPresent (r : Visit) (hr : r ∈ visitData) (k n : Nat) (hk : (k,n) ∈ r.hits) :
    ∃ a ks, src.layout.lookup r.field = some (a,ks) ∧ k ∈ ks ∧ 0 < n :=
  present (by decide +kernel) r hr k n hk
"""
    return ("import ORProof.KeyedVisits\n"+module+source+
            "".join(f"run_cmd ORProof.audit `{n}\n" for n in VISITS))


def reify(result, *, rational=False):
    """Emit the actual typed term keys, with no back-translation to source syntax."""
    model = declare(result["problem"])
    instance = model.bind(result["data"])
    if instance.id != result["instance"]:
        raise Diagnostic("E_BINDING", "/instance", "same typed instance", "mismatch")
    if type(rational) is not bool:
        raise Diagnostic("E_SCOPE", "/rational", "Boolean flag", rational)
    size = 0
    for d in (*model.params, *model.decisions):
        kind = d.kind.element if isinstance(d.kind, Vector) else d.kind
        if kind not in ("Nat", "Int") and not (rational and kind == "Rat" and not d.domain):
            raise Diagnostic("E_CAPABILITY", "/declarations", "numeric parameters and integral decisions"
                             if rational else "integer map profile", kind)
        if d.domain:
            size += d.kind.size if isinstance(d.kind, Vector) else 1

    def term(t):
        if t.kind == "Rat" and not rational:
            raise Diagnostic("E_CAPABILITY", t.path, "integer map profile", t.kind)
        for a in t.args:
            term(a)

    for t in (*model.assumptions, *model.constraints, model.objective):
        term(t)
    limit("/box", "coordinates", 32, size)
    limit("/box", "decisions", 256, result["decisions"])
    ir = dict(schema="orproof.keyed-ir.v1", sets=result["sets"], layouts=result["layouts"],
              params={d.name:d.key()[1] for d in model.params},
              decisions={d.name:dict(type=d.key()[1], domain=list(d.domain)) for d in model.decisions},
              assumptions=[t.key() for t in model.assumptions], constraints=[t.key() for t in model.constraints],
              objective=model.objective.key(), direction=model.direction)
    return ir, {k:canonical(v) for k,v in instance.parameters}


def outcome_rows(result):
    """Flatten in declaration order, then sort points in the Lean box order."""
    instance = declare(result["problem"]).bind(result["data"])
    domain = decision_domain(instance, 256)
    if domain is None:
        raise Diagnostic("E_BUDGET", "/outcomes", "at most 256 decisions", "too many")
    count, points = domain
    limit("/outcomes", "constraint results", MODULE.nodes, count * len(instance.problem.constraints))
    ceiling = 10 ** INTEGER_DIGITS
    rows = []
    for point in points:
        coords = []
        for d in instance.problem.decisions:
            v = point[d.name]
            coords.extend(v if isinstance(d.kind, Vector) else [v])
        value = instance.evaluate(point)
        if abs(value.objective.numerator) >= ceiling or value.objective.denominator >= ceiling:
            raise Diagnostic("E_BUDGET", "/outcomes", "wire-sized rational pair", "too large")
        rows.append(dict(point=coords, flags=list(value.constraints),
                         numerator=value.objective.numerator, denominator=value.objective.denominator))
    if len(rows) != count or count != result["decisions"]:
        raise Diagnostic("E_COVERAGE", "/outcomes", result["decisions"], len(rows))
    return sorted(rows, key=lambda row: row["point"])


def add_outcomes(module, rows):
    text = json.dumps(MODULE.encode(rows, "/outcomes").decode(), ensure_ascii=False)
    return module + f"""def results : List Outcome := readOutcomes {text}
theorem exactResults : outcomes false src = some results ∧ outcomes true ir = some results :=
  by decide +kernel
run_cmd ORProof.audit `exactResults
"""


def optimum_answer(rows, direction):
    """Rows are sorted in box order, so a tie keeps the first decision."""
    compare = min if direction == "minimize" else max
    best = compare((r for r in rows if all(r["flags"])), default=None,
                   key=lambda r: Fraction(r["numerator"], r["denominator"]))
    if best is None:
        return dict(status="infeasible")
    return dict(status="optimal", point=best["point"],
                numerator=best["numerator"], denominator=best["denominator"])


OPTIMAL = ("ORProof.Keyed.exactAnswer", "sourceAnswer", "denseAnswer")


def add_optimum(module, answer):
    value = "none"
    if answer["status"] == "optimal":
        p, n, d = answer["point"], answer["numerator"], answer["denominator"]
        value = f"(some ({p}, ({n} : Int), ({d} : Nat)))"
    return ("import ORProof.KeyedOptimal\n" + module + f"""
theorem sourceAnswer : Exact false src {value} :=
  exactAnswer _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem denseAnswer : Exact true ir {value} :=
  exactAnswer _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
""" + "".join(f"run_cmd ORProof.audit `{n}\n" for n in OPTIMAL))


def generate(problem, data, ir, values, count):
    def literal(text):
        return json.dumps(text, ensure_ascii=False)

    if type(count) is not int or not 1 <= count <= 256:
        raise Diagnostic("E_BUDGET", "/decisions", "1..256", count)
    typed = MODULE.encode(ir, "/ir").decode()
    bound = MODULE.encode(values, "/values").decode()
    body = f"""import ORProof.KeyedTypes
open ORProof.Keyed ORProof.Semantics
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
def src : Model := readKeyed {literal(problem)} {literal(data)}
def ir : Model := readDense {literal(typed)} {literal(bound)}
def termKeys : TermKeys := readTermKeys {literal(typed)}
theorem termTypes : matchesTypes termKeys ir = true := by decide +kernel
theorem alignedData : aligned src ir := by decide +kernel
theorem decisionBox : src.choices = ir.choices ∧ (box (vars src)).length = {count} := by decide +kernel
theorem sameObservations : agrees src ir = true := by decide +kernel
theorem pointwiseTranslation (p : Point) (hp : inside (vars src) p) :
    inside (vars ir) p ∧ src.direction = ir.direction ∧
    ∃ flags cost, observe false src p = some (flags, cost) ∧ observe true ir p = some (flags, cost) :=
  preserves sameObservations p hp
"""
    return body + "".join(f"run_cmd ORProof.audit `{n}\n" for n in AUDITS)


def certify(problem, data, expected, *, rational=False, optimum=False):
    if type(optimum) is not bool:
        raise Diagnostic("E_SCOPE", "/optimum", "Boolean flag", "invalid")
    spec = MODULE.parse(problem, "/problem")
    result = expand(spec, MODULE.parse(data, "/data"), points=256)
    result["inputs"] = [kernel.digest(t) for t in (problem, data)]
    if identity(REPORT_SCHEMA, result) != expected:
        raise Diagnostic("E_EVIDENCE", "/expansion", "fresh expansion", "mismatch")
    if not rational:
        # An empty binder may erase a rational literal from the typed vector form.
        pending = [*spec["assumptions"], *spec["constraints"], spec["objective"]]
        while pending:
            expr = pending.pop()
            if isinstance(expr, dict):
                raise Diagnostic("E_CAPABILITY", "/problem", "integer map profile", "Rat")
            if isinstance(expr, list):
                pending.extend(expr[1:])
    visits = visit_rows(result)
    ir, values = reify(result, rational=rational)
    outcomes = outcome_rows(result) if rational or optimum else None
    checks = obligations.keyed(problem, data, result, visits, outcomes)
    if optimum:
        answer = optimum_answer(outcomes, spec["direction"])
        obligations.keyed_optimum(checks, answer)
    module = generate(problem, data, ir, values, result["decisions"])
    module = add_visits(module, visits) + """theorem reachedDomains (p : Point) (hp : inside (vars src) p) :
    ModelDomain false src p ∧ ModelDomain true ir p :=
  bothDomains sameObservations p hp
"""
    module += "".join(f"run_cmd ORProof.audit `{n}\n" for n in DOMAINS)
    audits = (*AUDITS, *VISITS, *DOMAINS)
    if outcomes is not None:
        module = add_outcomes(module, outcomes)
        audits += ("exactResults",)
    extra = ()
    if optimum:
        module = add_optimum(module, answer)
        audits += OPTIMAL
        extra = ("KeyedOptimal",)
    module, names = checks.attach(module, audits)
    version = kernel.build(kernel.ROOT)
    build = kernel.lake(kernel.ROOT, "build", "ORProof.KeyedVisits", "ORProof.KeyedTypes", "ORProof.Expected",
                        *("ORProof."+name for name in extra))
    if build.returncode:
        raise RuntimeError(build.stdout[-1200:])
    status, axioms, _ = kernel.audited_module(kernel.ROOT, module, names)
    if status != "accepted":
        raise Diagnostic("E_PROOF", "/translation", "complete kernel audit", status)
    libs = {k:kernel.digest((kernel.ROOT/"ORProof"/(k+".lean")).read_text(encoding="utf8")) for k in LIBS+extra}
    scope = "rational_instance" if rational else "integer_instance"
    return dict(status="proved", scope=scope, module=kernel.digest(module),
                inputs=result["inputs"], expansion=expected, typed=identity("keyed-ir", [ir, values]),
                instance=result["instance"], decisions=result["decisions"], toolchain=version,
                axioms=axioms, libraries=libs, trust=["host_type_check", "lean_json_decoder", "ir_reification"],
                types=dict(theorem="termTypes", scope="dense_terms", documents="exact_utf8"),
                domains=dict(theorem="reachedDomains", scope="all_assignments", source=True, dense=True),
                family="open", execution="open", visit_counts="source_recomputed", visits=visits,
                **({"outcomes": outcomes} if outcomes is not None else {}),
                **({"answer": answer} if optimum else {}))
