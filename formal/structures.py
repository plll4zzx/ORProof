"""Lower a typed user rule to an abstract Lean theorem and a checked application."""
from core.math import Diagnostic
from .kernel import ROOT, audited_module, build, check_module, digest


def _variables(n):
    return " ".join(f"x{i}" for i in range(n))


def _formula(law, carrier, prefix):
    def emit(term):
        if term.op == "literal":
            return str(term.value)
        if term.op == "global":
            op, slots = law.calls[int(term.value)]
            args = " ".join(f"x{j}" for j in slots)
            return f"({prefix}{op} {args})"
        symbol = {"+": "+", "==": "=", "<=": "≤", "<": "<"}[term.op]
        return f"({emit(term.args[0])} {symbol} {emit(term.args[1])})"

    return f"∀ ({_variables(law.arity)} : {carrier}), {emit(law.predicate)}"


def _table(data):
    if isinstance(data, tuple):
        return "#v[" + ", ".join(map(_table, data)) + "]"
    return str(data)


def _definition(i, arity, n, table):
    kind = "Nat"
    for _ in range(arity):
        kind = f"(Vector {kind} {n})"
    body = f"({_table(table)} : {kind})"
    for k in range(arity):
        body = f"({body}.get x{k})"
    return f"def tab{i} ({_variables(arity)} : Fin {n}) : Nat := {body}"


def render(rule, instance=None):
    """Only generated indices, closed syntax and validated natural numbers enter Lean."""
    structure = rule.structure
    if instance is not None and instance.structure.id != structure.id:
        raise Diagnostic("E_SUBJECT", "/instance", structure.id, instance.structure.id)
    params = ["{A : Type}"]
    for i, (_, arity) in enumerate(structure.operations):
        params.append(f"(op{i} : {'A → ' * arity}Nat)")
    for j in rule.required:
        params.append(f"(h{j} : {_formula(structure.laws[j][1], 'A', 'op')})")
    lines = ["import ORProof.Audit", "import Std", "",
             f"theorem abstractRule {' '.join(params)} :",
             f"    {_formula(rule.conclusion, 'A', 'op')} := by",
             f"  intro {_variables(rule.conclusion.arity)}"]
    for i, (j, slots) in enumerate(rule.uses):
        args = " ".join(f"x{k}" for k in slots)
        lines.append(f"  have step{i} := h{j} {args}")
    lines.append("  omega")
    declarations = ["abstractRule"]
    if instance is not None:
        n = instance.size
        args = [f"(A := Fin {n})"]
        for i, (_, arity) in enumerate(structure.operations):
            lines.append(_definition(i, arity, n, instance.tables[i]))
            args.append(f"tab{i}")
        for j in rule.required:
            name = f"property{j}"
            goal = _formula(structure.laws[j][1], f"Fin {n}", "tab")
            lines.append(f"theorem {name} : {goal} := by decide")
            declarations.append(name)
            args.append(name)
        goal = _formula(rule.conclusion, f"Fin {n}", "tab")
        lines.append(f"theorem appliedRule : {goal} := abstractRule {' '.join(args)}")
        declarations.append("appliedRule")
    lines.extend(f"run_cmd ORProof.audit `{name}" for name in declarations)
    return "\n".join(lines) + "\n", declarations


def check_rule(rule, instance=None):
    source, declarations = render(rule, instance)
    structure = rule.structure
    files = [ROOT / "ORProof/Audit.lean", ROOT / "lean-toolchain", ROOT / "kernel.py",
             ROOT / "lake-manifest.json", ROOT / "lakefile.toml", ROOT / "structures.py",
             ROOT.parent / "core/math/structure.py", ROOT.parent / "core/math/terms.py",
             ROOT.parent / "core/math/data.py"]
    report = dict(schema="orproof.rule-report.v1", structure=structure.id, theorem=rule.id,
                  instance=instance.id if instance else None, target_source=source,
                  target_sha256=digest(source), encoding="trusted", implementation_refinement="open",
                  required=[structure.laws[j][0] for j in rule.required],
                  capabilities=dict(expressible=True, executable_operations=instance is not None,
                                    theorem_is_program=False, kernel_checked=False),
                  sources={f.relative_to(ROOT.parent).as_posix(): digest(f.read_text(encoding="utf-8"))
                           for f in files})
    if instance:
        for j in rule.required:
            name, law = structure.laws[j]
            example = instance.counterexample(law)
            if example is not None:
                return dict(report, status="refuted_law", diagnostic=dict(
                    code="E_LAW", path=f"/laws/{name}", counterexample=example))
    version = build(ROOT)
    status, axioms, log = audited_module(ROOT, source, declarations, backend=check_module)
    if status == "accepted":
        report["capabilities"]["kernel_checked"] = True
        status = "instantiated" if instance else "conditional"
    else:
        report["log"] = log
    return dict(report, status=status, toolchain=version, axioms=axioms)
