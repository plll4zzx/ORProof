"""Render the typed problem independently of the raw JSON elaborator and proof package."""
from core.math import Diagnostic, Vector, canonical, identity
from core.contracts.spec import declare_contract
from core.problem import declare
from core.revision import require
from core.wire import MODULE, REPORT
from formal.expected import literal
from formal import kernel
from formal.stack_machine import Encode

INFIX = {"+": "+", "-": "-", "*": "*", "<": "<", "<=": "≤", "==": "=", "and": "∧", "or": "∨"}


def cast(text, kind):
    return f"(Int.ofNat {text})" if kind == "Nat" else text


def number(value, kind):
    require(type(value) is int and kind in ("Nat", "Int"), "E_ENCODING", "/value", "integer", "other")
    return f"({value} : {kind})"


def expression(t, names, bound=(), checks=None, params=()):
    op = t.op
    if op == "literal":
        if t.kind == "Bool":
            return "True" if t.value else "False"
        return number(t.value, t.kind)
    if op == "global":
        return names[t.value]
    if op == "local":
        return bound[t.value][0]
    a, b, *_ = t.args
    left = expression(a, names, bound, checks, params)
    if op in ("sum", "maximum"):
        require(a.op in ("literal", "global"), "E_ENCODING", a.path,
                "declared dimension or constant", "computed aggregate extent")
        var = f"j{len(bound)}"
        body = expression(b, names, ((var, a.key()), *bound), checks, params)
        if op == "maximum":
            empty = t.args[2]
            require(b.kind in ("Nat", "Int") and empty.op == "literal" and empty.kind == "Nat" and empty.value == 0,
                    "E_ENCODING", t.path, "integer maximum with empty zero", "unsupported")
            fn = "ORProof.Indexed.peak" if b.kind == "Nat" else "ORProof.FamilySource.maxI"
            return f"({fn} {left} (fun {var} : Nat => {body}))"
        fn = "ORProof.Indexed.sumN" if b.kind == "Nat" else "ORProof.FamilySource.sumI"
        return f"({fn} {left} (fun {var} : Nat => {body}))"
    right = expression(b, names, bound, checks, params)
    if op == "ceil_div":
        require(a.kind == b.kind == "Nat" and b.op == "literal" and b.value > 0,
                "E_ENCODING", t.path, "Nat ceiling with positive literal divisor", "unsupported")
        return f"(({left} + {number(b.value-1, 'Nat')}) / {right})"
    if op == "at":
        size = a.kind.size
        key = ["global", "Nat", size, []] if isinstance(size, str) else ["literal", "Nat", size, []]
        if checks is not None and b.op == "at" and b.args[1].op == "local":
            # The inner access was checked against its own binder above.
            # Require the resulting parameter values to fit the outer axis
            # even for infeasible or unselected decisions.
            index = b.args[0]
            require(a.op == index.op == "global" and b.kind == "Nat" and index.value in params,
                    "E_ENCODING", t.path, "natural parameter index vector", "unsupported indirect read")

            def extent(axis):
                return names[axis] if isinstance(axis, str) else number(axis, "Nat")
            checks.append(f"(∀ i : Nat, i < {extent(index.kind.size)} → {names[index.value]} i < {extent(size)})")
        else:
            require(a.op == "global" and b.op == "local" and bound[b.value][1] == key,
                    "E_ENCODING", t.path, "index bound by an aggregate on this dimension", "unproved access")
        return f"({left} {right})"
    if op == "-" or "Int" in (a.kind, b.kind):
        left, right = cast(left, a.kind), cast(right, b.kind)
    if op in ("min", "max"):
        return f"({op} {left} {right})"
    if op not in INFIX:
        raise Diagnostic("E_ENCODING", t.path, "total integer expression", op)
    return f"({left} {INFIX[op]} {right})"


def quality(goal, model, params, cost, ys, other, rival):
    def compare(actual, reference):
        left, right = (actual, reference) if model.direction == "minimize" else (reference, actual)
        if goal.kind == "optimal":
            return f"{left} ≤ {right}"
        return f"{goal.amount.denominator} * {left} ≤ {goal.amount.numerator} * {right}"

    universal = f"∀ {ys}, {other} → "
    if goal.kind == "optimal":
        return universal + compare(cost, rival)
    cost, rival = (cast(x, model.objective.kind) for x in (cost, rival))
    domain = universal + f"0 ≤ {rival} ∧ "
    if goal.reference == "optimum":
        return domain + compare(cost, rival)
    bound = cast(expression(goal.bound, params), goal.bound.kind)
    valid = f"{bound} ≤ {rival}" if goal.reference == "lower" else f"{rival} ≤ {bound}"
    return f"0 ≤ {bound} ∧ ({domain}{valid}) ∧ {compare(cost, bound)}"


def branching(current):
    return any(b.op == "choose" for p in current.revision.program.procedures for b in p.blocks)


def statement(current, *, branch=False):
    contract = current.analysis.contract
    model = current.instance.problem
    require(not current.projection and contract.problem == model
            and contract.actions == "all" and contract.steps is None
            and len(contract.guarantees) == 1 and
            (contract.guarantees[0].kind, contract.scope, contract.stop) in (
                ("optimal", "instance", "decision"), ("optimal", "family", "solution"),
                ("ratio", "instance", "solution"), ("ratio", "family", "solution")),
            "E_CAPABILITY", "/contract", "single unbounded all-action optimal or ratio goal", "unsupported")
    params = {v.name:f"p{i}" for i,v in enumerate(model.params)}
    require(list(params) == [k for k,_ in current.instance.parameters],
            "E_BINDING", "/params", "canonical argument order", "different")
    outputs = [d.name for d in model.decisions]
    if not branch:
        for proc in current.revision.program.procedures:
            for block in proc.blocks:
                require(block.op != "choose", "E_CAPABILITY", block.path, "deterministic instruction", block.op)
    for block in current.revision.program.procedures[0].blocks:
        if block.op == "return":
            require([name for name,_ in block.args] == outputs, "E_BINDING", block.path,
                    "canonical decision order", "different")
    require(bool(outputs), "E_CAPABILITY", "/decisions", "nonempty integer decisions", "empty")

    def extent(size):
        return params[size] if isinstance(size, str) else number(size, "Nat")

    def binder(v, name):
        vec = isinstance(v.kind, Vector)
        base = v.kind.element if vec else v.kind
        require(base in ("Nat", "Int"), "E_ENCODING", "/declarations", "Nat or Int", str(base))
        kind = "Nat → "+base if vec else base
        return f"({name} : {kind})"

    def cells(variables, names):
        out = []
        for v in variables:
            x = names[v.name]
            if isinstance(v.kind, Vector):
                term = cast(f"({x} i.val)", v.kind.element)
                out.append(f"(List.ofFn (fun i : Fin {extent(v.kind.size)} => {term}))")
            else:
                out.append("["+cast(x, v.kind)+"]")
        return "["+", ".join(out)+"]"

    def decision(prefix):
        names = {**params, **{v.name:prefix+str(i) for i,v in enumerate(model.decisions)}}
        binders = " ".join(binder(v, names[v.name]) for v in model.decisions)
        conditions = []
        for v in model.decisions:
            kind, x = v.kind, names[v.name]
            elem = kind.element if isinstance(kind, Vector) else kind
            lo, hi = (number(i, elem) for i in v.domain)
            if isinstance(kind, Vector):
                conditions.append(f"(∀ i : Nat, i < {extent(kind.size)} → {lo} ≤ {x} i ∧ {x} i ≤ {hi})")
            else:
                conditions.append(f"({lo} ≤ {x} ∧ {x} ≤ {hi})")
        checks = []
        conditions.extend(expression(t, names, checks=checks, params=params) for t in model.constraints)
        return binders, "("+" ∧ ".join(conditions)+")", expression(model.objective, names, checks=checks, params=params), names, checks

    inputs = " ".join(binder(v, params[v.name]) for v in model.params)
    assumptions = "".join(expression(t, params)+" →\n" for t in model.assumptions)
    xs, valid, cost, result, checks = decision("x")
    ys, other, rival, _, rival_checks = decision("y")
    require(checks == rival_checks, "E_ENCODING", "/decisions", "shared input bounds", "different")
    safety = "".join(item+" ∧\n" for item in checks)
    relation = quality(contract.guarantees[0], model, params, cost, ys, other, rival)
    prefix = f"∀ {inputs},\n" if inputs else ""
    start = f"{prefix}{assumptions}{safety}let m : Program := ⟨{cells(model.params, params)}, submitted.procs⟩"
    if branch:
        return f"""{start}
∃ s, start m = some s ∧ (∃ d, ORProof.StackPaths.Closed m true d s) ∧
  (∃ r, ORProof.StackPaths.Walk m true s r) ∧
  ∀ r, ORProof.StackPaths.Walk m true s r →
    ∃ {xs}, r.answer = {cells(model.decisions, result)} ∧
      {valid} ∧
      ({relation})"""
    return f"""{start}
∃ r : Report, check m r = true ∧
  (∃ {xs}, r.answer = {cells(model.decisions, result)} ∧
    {valid} ∧
    ({relation})) ∧
  ∀ s : Report, check m s = true → r = s"""


def goals(current, namespace, *, branch=False):
    raw = dict(current.documents)
    keys = REPORT.encode(Encode(current).keys(), "/keys").decode()
    typed = statement(current, branch=branch)
    reader = "readBranchGoal" if branch else "readFamilyGoal"
    source = (f"{reader} {literal(raw['problem'])} {literal(raw['contract'])} {literal(keys)} "
              f"{literal(current.analysis.contract.scope)}")
    return f"""def submitted : Program := readStackMachine {literal(keys)} {literal(raw['instance'])}
def sourceGoal : Prop := {source}
def typedGoal : Prop := {typed}
run_cmd ORProof.expectData `{namespace}.sourceGoal `{namespace}.typedGoal
def sourceStatement : Prop := typedGoal"""


def goal_field(current):
    return "approximation" if current.analysis.guarantee.kind == "ratio" else "optimality"


def description(current, *, branch=False):
    text = statement(current, branch=branch)
    obligation = identity("orproof.family-goal.v1", [current.task_ref, current.id, current.analysis.id,
                          current.revision.program.id, Encode(current).keys(), text])
    g = current.analysis.guarantee
    extra = (dict(amount=canonical(g.amount), reference=g.reference, direction=current.instance.problem.direction,
                  bound=g.bound.key() if g.bound else None) if g.kind == "ratio" else {})
    return dict(statement=text, digest=kernel.digest(text), obligation=obligation, **extra,
                contract=current.analysis.contract.id,
                problem=current.instance.problem.id, scope=current.analysis.contract.scope,
                parameters=[v.name for v in current.instance.problem.params],
                decisions=[v.name for v in current.instance.problem.decisions])


def diagnose(current, log):
    """Only localize an already rejected alignment. Never use a second parse as evidence."""
    if "invalid family goal" not in log and "ORPROOF_INPUT" not in log:
        return
    path = "/goal"
    if "parameter order" in log:
        path = "/program/parameters"
    elif "decision order" in log:
        path = "/program/return"
    elif "guarantee" in log or "contract scope" in log:
        path = "/contract"
    else:
        original = declare(MODULE.parse(dict(current.documents)["problem"], "/problem"))
        typed = current.instance.problem
        for field in ("params", "decisions", "assumptions", "constraints", "direction", "objective"):
            left, right = getattr(original, field), getattr(typed, field)
            if left != right:
                path = "/problem/"+field
                if field in ("constraints", "assumptions"):
                    i = next((i for i,(a,b) in enumerate(zip(left, right)) if a != b), min(len(left), len(right)))
                    path += "/"+str(i)
                break
        if path == "/goal":
            raw = MODULE.parse(dict(current.documents)["contract"], "/contract")
            original = declare_contract(typed, raw, current.analysis.contract.instances)
            for field in ("kind", "amount", "reference", "bound"):
                if getattr(original.guarantees[0], field) != getattr(current.analysis.guarantee, field):
                    path = "/contract/guarantees/0/"+field
                    break
    raise Diagnostic("E_BINDING", path, "alignment of original and typed family goals", "mismatch")


def preview(current):
    """Produce an independently checkable proof context, without a candidate proof."""
    ns = "ORProof.FamilyTask"
    branch = branching(current)
    source = f"""import ORProof.FamilySource
namespace {ns}
open StackMachine
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
{goals(current, ns, branch=branch)}
theorem aligned : sourceGoal = typedGoal := rfl
end {ns}
run_cmd ORProof.audit `{ns}.aligned
"""
    status, axioms, log = kernel.audited_module(kernel.ROOT, source, [ns+".aligned"])
    if status != "accepted":
        diagnose(current, log)
    require(status == "accepted", "E_KERNEL", "/goal", "matching source and typed proposition", status)
    return dict(**{goal_field(current):description(current, branch=branch)}, task=current.task_ref, revision=current.id,
                program=current.revision.program.id, module=kernel.digest(source), source=source,
                axioms=axioms, alignment="matched", family="open")
