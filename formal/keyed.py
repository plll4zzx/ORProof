"""Instance translation proof for ordered finite integer maps."""
import json

from core.finite import REPORT_SCHEMA, expand
from core.math import Diagnostic, Vector, identity
from core.problem import declare
from core.wire import MODULE, limit
from formal import expected as obligations, kernel

AUDITS = ("ORProof.Semantics.coverage", "ORProof.Keyed.preserves", "alignedData",
          "decisionBox", "sameObservations", "pointwiseTranslation")
LIBS = ("Keyed", "Semantics", "Optimization", "Loop", "Transform", "Audit", "Expected")


def reify(result):
    """Emit the actual typed term keys, with no back-translation to source syntax."""
    model = declare(result["problem"])
    instance = model.bind(result["data"])
    if instance.id != result["instance"]:
        raise Diagnostic("E_BINDING", "/instance", "same typed instance", "mismatch")
    size = 0
    for d in (*model.params, *model.decisions):
        kind = d.kind.element if isinstance(d.kind, Vector) else d.kind
        if kind not in ("Nat", "Int"):
            raise Diagnostic("E_CAPABILITY", "/declarations", "integer map profile", kind)
        if d.domain:
            size += d.kind.size if isinstance(d.kind, Vector) else 1

    def term(t):
        if t.kind == "Rat":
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
    return ir, dict(instance.parameters)


def generate(problem, data, ir, values, count):
    def literal(text):
        return json.dumps(text, ensure_ascii=False)

    if type(count) is not int or not 1 <= count <= 256:
        raise Diagnostic("E_BUDGET", "/decisions", "1..256", count)
    typed = MODULE.encode(ir, "/ir").decode()
    bound = MODULE.encode(values, "/values").decode()
    body = f"""import ORProof.Keyed
open ORProof.Keyed ORProof.Semantics
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
def src : Model := readKeyed {literal(problem)} {literal(data)}
def ir : Model := readDense {literal(typed)} {literal(bound)}
theorem alignedData : aligned src ir := by decide +kernel
theorem decisionBox : src.choices = ir.choices ∧ (box (vars src)).length = {count} := by decide +kernel
theorem sameObservations : agrees src ir = true := by decide +kernel
theorem pointwiseTranslation (p : Point) (hp : inside (vars src) p) :
    inside (vars ir) p ∧ src.direction = ir.direction ∧
    ∃ flags cost, observe false src p = some (flags, cost) ∧ observe true ir p = some (flags, cost) :=
  preserves sameObservations p hp
"""
    return body + "".join(f"run_cmd ORProof.audit `{n}\n" for n in AUDITS)


def certify(problem, data, expected):
    result = expand(MODULE.parse(problem, "/problem"), MODULE.parse(data, "/data"), points=256)
    result["inputs"] = [kernel.digest(t) for t in (problem, data)]
    if identity(REPORT_SCHEMA, result) != expected:
        raise Diagnostic("E_EVIDENCE", "/expansion", "fresh expansion", "mismatch")
    checks = obligations.keyed(problem, data, result)
    ir, values = reify(result)
    module = generate(problem, data, ir, values, result["decisions"])
    module, names = checks.attach(module, AUDITS)
    version = kernel.build(kernel.ROOT)
    build = kernel.lake(kernel.ROOT, "build", "ORProof.Keyed", "ORProof.Expected")
    if build.returncode:
        raise RuntimeError(build.stdout[-1200:])
    status, axioms, _ = kernel.audited_module(kernel.ROOT, module, names)
    if status != "accepted":
        raise Diagnostic("E_PROOF", "/translation", "complete kernel audit", status)
    libs = {k:kernel.digest((kernel.ROOT/"ORProof"/(k+".lean")).read_text(encoding="utf8")) for k in LIBS}
    return dict(status="proved", scope="integer_instance", module=kernel.digest(module),
                inputs=result["inputs"], expansion=expected, typed=identity("keyed-ir", [ir, values]),
                instance=result["instance"], decisions=result["decisions"], toolchain=version,
                axioms=axioms, libraries=libs, trust=["host_type_check", "lean_json_decoder", "ir_reification"],
                family="open", execution="open", visit_counts="open")
