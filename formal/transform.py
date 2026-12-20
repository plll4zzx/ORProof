"""Specialize typed maps and original decision predicates into Lean obligations."""
from math import lcm
import subprocess

from core.math import Diagnostic, Vector, scalar
from core.transforms import Affine, bind
from core.transforms.lift import lift
from .analysis import Encoder, Number
from .kernel import ROOT, audited_module, build, check_module, digest, lake

GENERIC = ["ORProof.Transform." + s for s in ("forwardTrans", "recoveryTrans", "liftBound", "liftEmpty")]


def _rat(x):
    return scalar("Rat", x, "/value")


def _encoder(endpoint, prefix="", name="x"):
    instance = endpoint.instance
    e = Encoder(instance, endpoint.unpack(tuple(a for a, _ in endpoint.box)))
    e.params = {prefix+k: v for k, v in e.params.items()}
    i = 0
    variables = {}
    for k, var in e.variables.items():
        if isinstance(var, tuple):
            variables[prefix+k] = tuple(Number(f"({name} {j})") for j in range(i, i+len(var)))
            i += len(var)
        else:
            variables[prefix+k] = Number(f"({name} {i})")
            i += 1
    e.variables = variables
    return e


def _flat(ep, point):
    out = []
    for d in ep.instance.problem.decisions:
        out.extend(point[d.name] if isinstance(d.kind, Vector) else [point[d.name]])
    return out


def _array(name, arg, values):
    rows = "".join(f"  | {i} => {v}\n" for i, v in enumerate(values))
    return f"def {name} {arg} : Point\n{rows}  | _ => 0\n"


def _components(e, entry):
    term = entry.term
    if entry.count is not None:
        return [e.emit(term, (j,)) for j in range(entry.count)]
    if isinstance(term.kind, Vector):
        if term.value in e.variables:
            return e.variables[term.value]
        return [_constant(x) for x in e.params[term.value]]
    return [e.emit(term)]


def _constant(v):
    if type(v) is bool:
        return "true" if v else "false"
    return Number(f"({v.numerator} : Int)", v.denominator)


def _input_goals(t, e):
    goals = [f"({e.emit(h)} = true)" for h in t.requires]
    for endpoint in (t.source, t.target):
        bound = _encoder(endpoint)
        goals.extend(f"({bound.emit(h)} = true)" for h in endpoint.instance.problem.assumptions)
    params = dict(t.target.instance.parameters)
    for entry in t.input_map:
        actual = params[entry.name]
        expected = actual if isinstance(actual, tuple) else (actual,)
        values = _components(e, entry)
        if len(values) != len(expected):
            raise Diagnostic("E_DIMENSION", entry.term.path, len(expected), len(values))
        for value, v in zip(values, expected):
            if type(v) is bool:
                goals.append(f"({value} = {_constant(v)})")
            else:
                unit = lcm(value.denominator, v.denominator)
                goals.append(f"({value.scaled(unit)} = {_constant(v).scaled(unit)})")
    return " ∧ ".join(goals + ["True"])


def _map(t, rule, e, choices):
    if rule.mapping is not None:
        return [v.scaled(1) for entry in rule.mapping for v in _components(e, entry)]
    if len(choices) > 64:
        raise Diagnostic("E_BUDGET", "/forward", "at most 64 relational choices in Lean", len(choices))
    # A finite selection witnesses existence, never a recovery procedure.
    values = ["0"]*len(t.target.box)
    for pair in reversed(choices):
        guards = [f"x {j} = ({v} : Int)" for j, v in enumerate(_flat(t.source, pair["source"]))]
        condition = " ∧ ".join(guards or ["True"])
        values = [f"(if {condition} then {v} else {old})"
                  for v, old in zip(_flat(t.target, pair["target"]), values)]
    return values


def _ineq(rule, x, y, scale, forward):
    # x and y already use common integer units.
    d = lcm(rule.scale.denominator, rule.offset.denominator)
    sx = f"{d} * {x}"
    sy = f"{int(rule.scale*d)} * {y} + ({int(rule.offset*d*scale)} : Int)"
    return f"{sy} ≤ {sx}" if forward else f"{sx} ≤ {sy}"


def render(chain, result):
    endpoints = chain.endpoints
    last = len(chain.links)
    models = []
    scale = 1
    for ep in endpoints:
        e = _encoder(ep)
        problem = ep.instance.problem
        checks = [f"({a} ≤ x {j} ∧ x {j} ≤ {b})" for j, (a, b) in enumerate(ep.box)]
        checks += [f"({e.emit(t)} = true)" for t in problem.constraints]
        cost = e.emit(problem.objective)
        models.append((" ∧ ".join(checks+["True"]), cost))
        scale = lcm(scale, cost.denominator)
    target = result["target"]
    forward, recovery = (chain.combined(k) for k in ("forward", "recovery"))
    if target["bound"] is not None:
        lb = endpoints[-1].sign * _rat(target["bound"])
        scale = lcm(scale, lb.denominator, forward(lb).denominator if forward else 1)
    lines = ["import ORProof.Transform", "import ORProof.Audit", "set_option maxHeartbeats 3000000",
             "set_option maxRecDepth 4096", "abbrev Point := Nat → Int"]
    names = list(GENERIC)

    def theorem(name, statement, proof):
        names.append(name)
        lines.append(f"theorem {name} {statement} := by\n  {proof}\n")

    for i, (checks, cost) in enumerate(models):
        lines.append(f"def ok{i} (x : Point) : Prop := {checks}")
        lines.append(f"def g{i} (x : Point) : Int := ({endpoints[i].sign} : Int) * {cost.scaled(scale)}")
    for i, t in enumerate(chain.links):
        e = _encoder(t.source, "src_", "x")
        other = _encoder(t.target, "dst_", "y")
        e.params.update(other.params)
        e.variables.update(other.variables)
        theorem(f"inputs{i}", ": "+_input_goals(t, e), "decide")
        lines.append(f"def rel{i} (x y : Point) : Prop := {e.emit(t.relation)} = true")
        for direct, rule in ((True, t.forward), (False, t.recovery)):
            if not rule:
                continue
            a, b, arg, op = (i, i+1, "x", "push") if direct else (i+1, i, "y", "pull")
            function = op+str(i)
            cells = _map(t, rule, e, result["links"][i]["witnesses"])
            lines.append(_array(function, f"({arg} : Point)", cells))
            out = f"({function} {arg})"
            x, y = ("x", out) if direct else (out, "y")
            inequality = _ineq(rule.cost, f"g{i} {x}", f"g{i+1} {y}", scale, direct)
            statement = (f"({arg} : Point) (h : ok{a} {arg}) : ok{b} {out} ∧ "
                         f"rel{i} {x} {y} ∧ {inequality}")
            tactic = "omega" if rule.mapping is not None else "(repeat' first | omega | split)"
            theorem(function+"OK", statement, f"simp [ok{a}] at h\n  "
                    f"simp [ok{b}, rel{i}, {function}, g{i}, g{i+1}] <;> {tactic}")

    mids = [f"p{i}" for i in range(1, last)]
    path = ["x", *mids, "y"]
    conditions = [f"ok{i} p{i} ∧ rel{i-1} {path[i-1]} p{i}" for i in range(1, last)]
    conditions.append(f"rel{last-1} {path[-2]} y")
    quant = f"∃ {' '.join(mids)} : Point, " if mids else ""
    lines.append(f"def related (x y : Point) : Prop := {quant}"+" ∧ ".join(conditions))
    for direct, combined in ((True, forward), (False, recovery)):
        if not combined:
            continue
        a, b, op = (0, last, "push") if direct else (last, 0, "pull")
        images = {a: "p"}
        uses = []
        before = "h"
        for i in (range(last) if direct else reversed(range(last))):
            s, t = (i, i+1) if direct else (i+1, i)
            uses.append(f"have link{i} := {op}{i}OK {images[s]} {before}")
            images[t] = f"({op}{i} {images[s]})"
            before = f"link{i}.1"
        witnesses = [images[i] for i in range(1, last)]
        for i in range(1, last):
            witnesses.extend([f"link{i-1 if direct else i}.1", f"link{i-1}.2.1"])
        witnesses.append(f"link{last-1}.2.1")
        rel = "⟨"+", ".join(witnesses)+"⟩" if mids else witnesses[0]
        cost = _ineq(combined, "g0 "+images[0], f"g{last} "+images[last], scale, direct)
        conclusion = f"ok{b} {images[b]} ∧ related {images[0]} {images[last]} ∧ {cost}"
        uses.append(f"refine ⟨{before}, {rel}, ?_⟩")
        uses.extend(f"have cost{i} := link{i}.2.2" for i in range(last))
        uses.append("omega")
        theorem(op+"Chain", f"(p : Point) (h : ok{a} p) : {conclusion}", "\n  ".join(uses))
        if not direct:
            back = images[0]

    if target["infeasible"]:
        theorem("emptyTarget", f"(p : Point) : ¬ok{last} p", f"simp [ok{last}] <;> omega")
        if forward:
            theorem("emptySource", "(p : Point) : ¬ok0 p", "intro h; exact emptyTarget _ (pushChain p h).1")
    if target["bound"] is not None:
        theorem("terminalBound", f"(p : Point) (h : ok{last} p) : ({int(lb*scale)} : Int) ≤ g{last} p",
                f"simp [ok{last}] at h\n  unfold g{last}\n  omega")
        if forward:
            theorem("sourceBound", f"(p : Point) (h : ok0 p) : ({int(forward(lb)*scale)} : Int) ≤ g0 p",
                    "have im := pushChain p h\n  have h1 := terminalBound _ im.1\n  have h2 := im.2.2\n  omega")
    if target["point"] is not None:
        lines.append(_array("terminal", "", _flat(endpoints[-1], target["point"])))
        theorem("terminalOK", f": ok{last} terminal", f"unfold ok{last}; decide")
        if recovery:
            lines.append("def restored : Point := (fun p : Point => "+back+") terminal")
            original = int(endpoints[0].sign*_rat(result["objective"])*scale)
            checks = [f"restored {j} = ({v} : Int)" for j, v in enumerate(_flat(endpoints[0], result["point"]))]
            theorem("recovered", f": ok0 restored ∧ g0 restored = ({original} : Int) ∧ "
                    + " ∧ ".join(checks+["True"]), "refine ⟨(pullChain terminal terminalOK).1, ?_⟩\n  decide")
            if "optimal" in result["conclusions"]:
                theorem("sourceOptimal", ": ok0 restored ∧ ∀ p, ok0 p → g0 restored ≤ g0 p",
                        "refine ⟨recovered.1, ?_⟩\n  intro p hp\n  rw [recovered.2.1]\n  exact sourceBound p hp")
            if result["normalized_loss"]:
                loss = Affine.read(result["normalized_loss"], "/loss")
                requested = Affine.read(target["loss"], "/target/loss")
                theorem("lossRule", "(src dest candidate out : Int)\n"
                        f"    (mapped : {_ineq(forward, 'src', 'dest', scale, True)})\n"
                        f"    (error : {_ineq(requested, 'candidate', 'dest', scale, False)})\n"
                        f"    (restoration : {_ineq(recovery, 'out', 'candidate', scale, False)}) : "
                        + _ineq(loss, "out", "src", scale, False), "omega")
                theorem("targetLoss", f"(z : Point) (hz : ok{last} z) : "
                        + _ineq(requested, f"g{last} terminal", f"g{last} z", scale, False),
                        f"have h := terminalBound z hz\n  simp [g{last}, terminal] at h ⊢ <;> omega")
                theorem("sourceLoss", "(p : Point) (h : ok0 p) : "+_ineq(loss, "g0 restored", "g0 p", scale, False),
                        "have image := pushChain p h\n  exact lossRule _ _ _ _ image.2.2 "
                        "(targetLoss _ image.1) (pullChain terminal terminalOK).2.2")
    if "equivalent" in result["conclusions"]:
        theorem("sameBounds", f"(l : Int) : (∀ p, ok0 p → l ≤ g0 p) ↔ (∀ p, ok{last} p → l ≤ g{last} p)",
                "constructor\n  · intro h p hp; have a := pullChain p hp; have := h _ a.1; have := a.2.2; omega"
                "\n  · intro h p hp; have a := pushChain p hp; have := h _ a.1; have := a.2.2; omega")
    lines.extend(f"run_cmd ORProof.audit `{name}" for name in names)
    return "\n".join(lines)+"\n", names, scale


def verify(instance, plan, evidence, *, goal="inspect", unit="cost", box=None, limit=100000):
    chain = bind(instance, plan, unit=unit, box=box)
    result = lift(chain, evidence, goal=goal, limit=limit)
    source, names, scale = render(chain, result)
    report = dict(chain=chain.id, scale=scale, declarations=names, target_source=source,
                  target_sha256=digest(source), translation="trusted", scope="instance_chain")
    try:
        version = build(ROOT)
        built = lake(ROOT, "build", "ORProof.Transform")
        if built.returncode:
            raise RuntimeError(built.stdout)
        status, axioms, log = audited_module(ROOT, source, names, backend=check_module)
    except (OSError, RuntimeError, subprocess.TimeoutExpired) as exc:
        return dict(report, status="unknown", reason="backend_unavailable", detail=str(exc))
    return dict(report, status="kernel_transform_checked" if status == "accepted" else status,
                toolchain=version, axioms=axioms, log="" if status == "accepted" else log)
