"""Tie integer vector instance proofs to independent Lean decoding of source documents."""
import json

from core.math import Vector
from core.revision import require
from formal import kernel


def applies(current):
    model = current.instance.problem
    if current.projection or len(model.decisions) != 1:
        return False
    d, = model.decisions
    def integer(kind):
        return (kind.element if isinstance(kind, Vector) else kind) in ("Nat", "Int")
    return (isinstance(d.kind, Vector) and integer(d.kind) and d.domain == (0, 1)
            and all(integer(p.kind) for p in model.params) and integer(model.objective.kind)
            and (current.analysis.guarantee.bound is None or integer(current.analysis.guarantee.bound.kind)))


def reify(current):
    instance, contract = current.instance, current.analysis.contract
    model, goal = instance.problem, current.analysis.guarantee
    amount = goal.amount if goal.kind == "ratio" else 1
    return [{p.name: p.key()[1] for p in model.params}, dict(instance.parameters),
            {d.name: dict(type=d.key()[1], domain=d.domain) for d in model.decisions},
            [t.key() for t in model.assumptions], [t.key() for t in model.constraints],
            model.objective.key(), model.direction,
            contract.scope, contract.actions, contract.stop, contract.steps, goal.kind, goal.reference,
            amount.numerator, amount.denominator, goal.bound.key() if goal.bound else None]


def attach(current, lines, names, encoder, point, comparison, claimed, best, ref, met, unit):
    require(unit == 1, "E_CAPABILITY", "/vector/scale", "integer vector terms", unit)
    docs = dict(current.documents)
    inputs = {}
    for key in ("problem", "instance", "contract"):
        require(key in docs and kernel.digest(docs[key]) == current.sources[key]["sha256"],
                "E_VERSION", "/imports/"+key, "original module text", "unavailable")
        inputs[key] = current.sources[key]["sha256"]
    name = current.instance.problem.decisions[0].name

    def vector(p):
        xs = p[name]
        require(all(type(x) is int and x in (0, 1) for x in xs), "E_DOMAIN",
                "/vector/decision", "binary integers", "invalid")
        return json.dumps(xs, separators=(",", ":"))

    raw = " ".join(json.dumps(docs[k], ensure_ascii=False) for k in inputs)
    require("units" in docs, "E_VERSION", "/units", "original unit declaration", "unavailable")
    unit_source = json.dumps(docs["units"], ensure_ascii=False)
    # Re-encode the typed labels independently of the source document. Wire
    # transports may permute object keys without changing the task identity.
    unit_ir = json.dumps(json.dumps(current.units, ensure_ascii=False, sort_keys=True), ensure_ascii=False)
    terms = json.dumps(json.dumps(reify(current), ensure_ascii=False, separators=(",", ":")), ensure_ascii=False)
    args = " ".join(f"x{i}" for i in range(len(encoder.binders)))
    xs = ",".join(f"(x{i}.val : Int)" for i in range(len(encoder.binders)))
    forall = "∀ " + " ".join(encoder.binders) + ", " if encoder.binders else ""
    bind = f"fun {args} => " if args else ""
    p, w = vector(point), vector(dict(comparison.witness))
    lines.insert(0, "import ORProof.VectorTask")
    lines.extend([
        "set_option maxHeartbeats 16000000", "set_option maxRecDepth 12000",
        "open ORProof.VectorTask",
        f"def vectorSource : Model := readVectorModel {raw}",
        f"def vectorIR : String := readVectorIR {terms}",
        f"def vectorUnits : UnitSource := readVectorUnits {unit_source}",
        f"theorem sourceUnitLabels : vectorUnits.signature = readVectorIR {unit_ir} := by decide +kernel",
        "theorem sourceUnits : unitsConsistent vectorSource vectorUnits = true := by decide +kernel",
        "theorem sourceIdentity : vectorSource.signature = vectorIR := by decide +kernel",
        f"theorem sourceDimension : vectorSource.size = {len(encoder.binders)} := by decide +kernel",
        f"theorem sourceMeaning : {forall}evaluate vectorSource [{xs}] = "
        f"some (feasible {args},cost {args}) := by decide +kernel",
        f"theorem sourceDomain : {forall}ModelDomain vectorSource [{xs}] := "
        f"{bind}evaluateDomain (sourceMeaning {args})",
        f"theorem sourceOptimum : Optimum vectorSource {w} ({best}) :=",
        "  certifyValue _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)",
        f"theorem sourceReference : lowerOrUpper vectorSource ({best}) = some benchmark := by decide +kernel",
        "theorem sourceReferenceDomain : ∀ t, vectorSource.bound = some t → Domain vectorSource [] [] t :=",
        "  referenceDomain sourceReference",
        f"theorem sourceExit : Exit vectorSource {p} ({claimed}) ({best}) ({ref}) {str(met).lower()} :=",
        "  certifyExit _ _ _ _ _ _ _ sourceOptimum" + " (by decide +kernel)" * 6])
    names.extend(["ORProof.VectorTask.certifyValue", "ORProof.VectorTask.certifyExit",
                  "sourceUnitLabels", "sourceUnits", "sourceIdentity", "sourceDimension", "sourceMeaning", "sourceOptimum",
                  "sourceReference", "sourceExit", "ORProof.VectorTask.evalDomain",
                  "ORProof.VectorTask.evaluateDomain", "ORProof.VectorTask.referenceDomain",
                  "sourceDomain", "sourceReferenceDomain"])
    return evidence(docs, inputs)


def evidence(docs, inputs):
    return dict(schema="orproof.integer-vector.v1", inputs=inputs, scope="instance",
                syntax="sourceIdentity", semantics="sourceMeaning", reference="sourceReference",
                domains=dict(model="sourceDomain", reference="sourceReferenceDomain",
                             scope="all_binary_assignments", host_counts="unchecked"),
                units=dict(labels="sourceUnitLabels", consistency="sourceUnits",
                           source=kernel.digest(docs["units"]), physical_meaning="open"),
                optimum="sourceOptimum", exit="sourceExit", decoding="host_text_and_lean_json_decoder",
                extraction="python_term_keys", runtime="open", family="open",
                libraries={k: kernel.digest((kernel.ROOT/"ORProof"/(k+".lean")).read_text(encoding="utf8"))
                           for k in ("VectorTask", "Semantics", "Optimization", "Loop", "Transform", "Audit")})
