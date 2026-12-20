"""Produce a bounded queue replay and a certificate for its actual exit."""
from collections import Counter
from fractions import Fraction
from math import lcm

from core.math import canonical, identity, loads, scalar
from core.problem.domain import decision_domain
from core.program import replay
from core.revision import require
from core.search import Ledger
from formal import box_trace, kernel
from formal.analysis import Encoder


def seq(items):
    return "[" + ", ".join(items) + "]"


def tuple_of(items):
    return "(" + ", ".join([*items, "()"]) + ")" if items else "()"


def instruction_set(proc):
    root = proc.blocks[proc.entry]
    require(
        root.op == "frontier" and sum(b.op == "while" for b in proc.blocks) <= 1,
        "E_CAPABILITY",
        "/queue",
        "one ordered frontier and at most one loop",
        root.op,
    )
    fields = {slot: key for key, slot in root.args[0]}
    variables = {
        "": "count",
        "rank": "mass",
        "left": "left",
        "free": "width",
        "first": "first",
        "last": "last",
        "closed": "closed",
        "empty": "empty",
        "bounded": "bounded",
        "found": "found",
        "prunable": "prunable",
    }
    binary = {"<": "lt", "<=": "le", "==": "eq", "and": "both", "or": "either", "+": "add", "-": "sub"}

    def term(t):
        if t.op == "literal" and type(t.value) is int:
            return f"(.lit ({t.value}))"
        if t.op == "global" and t.value in fields:
            return "." + variables[fields[t.value]]
        require(t.op in binary and len(t.args) == 2, "E_CAPABILITY", t.path, "queue expression", t.op)
        return f"(.{binary[t.op]} {term(t.args[0])} {term(t.args[1])})"

    def block(b):
        op = b.op
        if op == "while":
            g, inv, rank = b.args
            require(len(inv) == 1, "E_CAPABILITY", b.path, "single invariant", len(inv))
            return f".loop {term(g)} {term(inv[0])} {term(rank)} {b.next} {b.alternate}"
        if op == "if":
            return f".test {term(b.args[0])} {b.next} {b.alternate}"
        if op in ("focus", "split"):
            require(op != "split" or b.args[1] is None, "E_CAPABILITY", b.path, "canonical split", op)
            return f".{op} {term(b.args[0])} {b.next}"
        if op in ("suspend", "finish"):
            return ".pause" if op == "suspend" else ".finish"
        require(
            op in ("frontier", "exclude", "prune", "visit"), "E_CAPABILITY", b.path, "queue instruction", op
        )
        return f".{'start' if op=='frontier' else op} {b.next}"

    return seq(block(b) for b in proc.blocks)


def encode(current, execution):
    task, inst = current.analysis, current.instance
    prog = current.revision.program
    require(
        not current.projection and task.contract.stop == "bounded" and len(prog.procedures) == 1,
        "E_CAPABILITY",
        "/queue",
        "direct bounded search",
        task.contract.stop,
    )
    domain = decision_domain(inst, 256)
    require(domain is not None, "E_BUDGET", "/domain", "at most 256 assignments", "too large")
    proc = prog.procedures[0]
    code = instruction_set(proc)
    x = replay(prog, task, inst, execution)
    partial = x.get("status") == "partial_checked"
    require(
        partial
        or (x.get("status") == "execution_checked" and x["output"]["kind"] in ("solution", "infeasible")),
        "E_EVIDENCE",
        "/exit",
        "paused frontier or closed decision",
        x.get("status"),
    )
    require(len(x["trace"]) <= 4096, "E_BUDGET", "/trace", "4096 steps", len(x["trace"]))
    cert = x["output"]["certificate"]
    machine_budget = dict(task.computation.limits).get("steps")
    budget = task.contract.steps if machine_budget is None else min(task.contract.steps, machine_budget)
    layout = Encoder(inst, next(domain[1]))
    scale = layout.emit(inst.problem.objective).denominator
    ledger = Ledger(inst)
    sign = 1 if ledger.minimize else -1
    annotations = [ledger.root]
    events = []
    previous = None
    focus = None
    for step in x["trace"]:
        op = step["op"]
        if op == "frontier":
            item = ".start"
        elif op == "focus":
            focus = step["index"]
            item = f".focus {focus}"
        elif op == "while":
            previous = step["rank"] if step["taken"] else None
            item = f".loop {str(step['taken']).lower()} {step['rank']}"
        elif op == "if":
            item = f".test {str(step['taken']).lower()}"
        elif op in ("finish", "suspend"):
            item = ".finish" if op == "finish" else ".pause"
        else:
            row = cert["events"][step["rule"]]
            ledger.transition(row["region"], op, axis=row.get("axis"), values=row.get("values"))
            children = [ledger.pending[k] for k in row.get("children", [])]
            annotations.extend(children)
            item = (op, row.get("axis"), children, step["pending"], step["rank"])
            focus = None
        events.append((step["block"], item))
    require(
        identity("queue-exit", ledger.output("suspend" if partial else "finish"))
        == identity("queue-exit", x["output"]),
        "E_EVIDENCE",
        "/exit",
        "same ordered queue and price",
        "mismatch",
    )
    for r in annotations:
        scale = lcm(scale, Fraction(r.dual).denominator)

    def price(raw):
        value = sign * scale * Fraction(raw)
        require(value.denominator == 1, "E_EXACT", "/queue", "integral price", str(value))
        return int(value)

    def region(r):
        box = seq(f"({lo},{hi})" for lo, hi in r.box)
        return f"⟨{box}, {price(r.dual)}, {str(bool(r.excluded)).lower()}⟩"

    def event(pc, item):
        if isinstance(item, tuple):
            op, axis, added, length, mass = item
            extra = f" {axis} {seq(region(r) for r in added)}" if op == "split" else ""
            item = f".{op}{extra} {length} {mass}"
        return f"({pc}, {item})"

    def option(value):
        return "none" if value is None else f"some ({value})"

    point = ledger.point
    witness = None if point is None else tuple_of(Encoder(inst, point).witness)
    prices = cert["bounds"]
    root_price = prices["lower" if ledger.minimize else "upper"]
    lower = price(scalar("Rat", root_price, "/bounds")) if root_price is not None else None
    require(
        (lower is None) == (x["output"]["kind"] == "infeasible"),
        "E_EVIDENCE",
        "/bounds",
        "bound for a nonempty frontier or incumbent",
        lower,
    )
    best = "none"
    if point is not None:
        coords = []
        for decl in inst.problem.decisions:
            val = point[decl.name]
            coords.extend(val if isinstance(val, list) else [val])
        best = f"some ({seq(map(str,coords))}, {price(ledger.best)})"
    remaining = seq(region(r) for r in ledger.pending.values())
    used = x["counts"]["steps"]
    final = (
        f"⟨{events[-1][0]}, {used}, {remaining}, {option(focus)}, {best}, "
        f"{option(previous)}, some {str(partial).lower()}⟩"
    )
    timed = seq(event(pc, item) for pc, item in events)
    lines = [
        "open ORProof ORProof.Queue",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 12000000",
        f"def program : List Op := {code}",
        f"def seed : Region := {region(ledger.root)}",
        f"def startState : State := initial seed {proc.entry}",
        f"def steps : Trace := {timed}",
        f"def target : State := {final}",
        f"def limit : Nat := {budget}",
        "theorem checkedRun : Queue.run program limit startState steps = some target := by decide +kernel",
        "theorem charged : target.used = startState.used + steps.length ∧ target.used ≤ limit :=",
        "  Queue.clock (by decide) checkedRun",
        f"theorem finalRank : rank target.queue = {ledger.rank} := by decide +kernel",
        f"theorem reportedBound : Queue.lower target.queue target.best = {option(lower)} := by decide +kernel",
    ]
    names = ["checkedRun", "charged", "finalRank", "reportedBound"]
    info = dict(
        contract_steps=task.contract.steps,
        machine_steps=machine_budget,
        limit=budget,
        steps=used,
        left=budget - used,
        remaining=ledger.rank,
        frontier=len(ledger.pending),
        unit=scale,
        normalized_lower=lower,
        direction=inst.problem.direction,
        bounds=prices,
        incumbent=point,
        objective=canonical(ledger.best),
        checked_points=domain[0],
        status="proved",
        scope="bounded_queue_execution",
        exit=x["output"]["kind"],
        trace=identity("queue-steps.v1", x["trace"]),
        queue=identity("queue-state.v1", cert),
    )
    return lines, names, info, layout, witness, ledger


def statements(lines, names, info, layout, witness, ledger):
    # Point is the product of the same finite binders used for feasibility
    # and cost. Their offsets, including negative bounds, are explicit.
    root = ledger.root.box
    size = len(root)
    indices = [f"x{i}" for i in range(size)]
    point_type = " × ".join([*(f"Fin {hi-lo+1}" for lo, hi in root), "Unit"])
    names_expr = ["p" + ".2" * i + ".1" for i in range(size)]
    params = " ".join(names_expr)
    coords = seq(f"(({lo} : Int) + {names_expr[i]}.val)" for i, (lo, _) in enumerate(root))
    price = f"(cost {params})" if ledger.minimize else f"(-(cost {params}))"
    places = " ".join(indices)
    binders = " ".join(layout.binders)
    forall = f"∀ {binders}, " if size else ""
    inst = tuple_of(indices)
    inc = "none" if witness is None else "some " + witness
    prior = f" ∨ objective {witness} ≤ objective {inst}" if witness else ""
    destruct = "  rcases x with ⟨" + ", ".join([*indices, "_"]) + "⟩" if size else "  cases x"
    # Recover a leaf directly from its coordinates. Modulo only constructs a
    # total Fin value. Equality to the original coordinates is checked below.
    candidate = tuple_of(
        f"⟨(((r.box[{i}]?.getD (0,0)).1 - ({lo} : Int)).toNat % {hi-lo+1}), Nat.mod_lt _ (by decide)⟩"
        for i, (lo, hi) in enumerate(root)
    )
    candidate_args = " ".join("(candidate r)" + name[1:] for name in names_expr)
    lines += [
        f"abbrev Point := {point_type}",
        f"def valid (p : Point) : Prop := feasible {params} = true",
        f"def objective (p : Point) : Int := {price}",
        f"def coords (p : Point) : List Int := {coords}",
        f"def best : Option Point := {inc}",
        "def batch := seed :: Queue.introduced steps",
        f"theorem domainCheck : {forall}feasible {places} = true → "
        f"Queue.contains seed.box (coords {inst}) = true := by decide +kernel",
        f"theorem labelPrices : {forall}feasible {places} = true → batch.all (fun r => decide (",
        f"    Queue.contains r.box (coords {inst}) = true → r.empty = false ∧ r.dual ≤ objective {inst})) = true :=",
        "  by decide +kernel",
        f"def candidate (r : Region) : Point := {candidate}",
        "theorem leafWitnesses : batch.all (fun r => decide (",
        f"    free r.box = [] → r.empty = false → feasible {candidate_args} = true ∧",
        "    coords (candidate r) = r.box.map Prod.fst ∧ objective (candidate r) = r.dual)) = true := by decide +kernel",
        "theorem checkedLabels : ∀ r ∈ batch, Annotated objective valid coords r := by",
        "  intro r hr",
        "  constructor",
        "  · intro x hx",
        "  " + destruct,
        f"    exact of_decide_eq_true (List.all_eq_true.mp (labelPrices {places} hx) r hr)",
        "  · intro fixed available",
        "    exact ⟨candidate r, of_decide_eq_true (List.all_eq_true.mp leafWitnesses r hr) fixed available⟩",
        "theorem preservation : Invariant objective valid coords target.queue target.best ∧",
        "    rank target.queue + transitions steps ≤ rank startState.queue := by",
        "  apply Queue.fromRoot _ checkedLabels checkedRun",
        "  intro x hx",
        destruct,
        f"  exact domainCheck {places} hx",
        f"theorem annotationCount : batch.length = {ledger.nodes} := by decide +kernel",
        f"theorem rootRank : rank startState.queue = {ledger.root.rank} := by decide +kernel",
        f"theorem progressCount : transitions steps = {len(ledger.events)} := by decide +kernel",
    ]
    names += ["domainCheck", "labelPrices", "leafWitnesses", "checkedLabels", "preservation",
              "annotationCount", "rootRank", "progressCount"]
    info["preservation"] = dict(
        scope="all_successful_queue_runs_with_valid_annotations",
        transitions=len(ledger.events),
        initial_rank=ledger.root.rank,
        annotations=ledger.nodes,
        labels="finite_instance",
        totality="open",
    )
    if info["exit"] == "infeasible":
        lines += [
            "theorem closedEmpty : target.queue = [] ∧ target.best = none ∧ target.stopped = some false := by decide +kernel",
            f"theorem noSolution : {forall}feasible {places} = false := by decide +kernel",
            "theorem emptyByRun : Regions.Empty valid :=",
            "  preservation.1.empty closedEmpty.1 closedEmpty.2.1",
        ]
        names += ["closedEmpty", "noSolution", "emptyByRun"]
        return
    lines += [
        f"def rootBound : Int := ({info['normalized_lower']})",
        "def active := Queue.Active valid coords target",
        "theorem mapped : target.best = best.map (fun p => (coords p, objective p)) := by decide +kernel",
        f"theorem coverAll : {forall}feasible {places} = true → "
        f"(Queue.live target.queue (coords {inst}) = true{prior}) := by decide +kernel",
        f"theorem prices : {forall}feasible {places} = true → "
        f"Queue.live target.queue (coords {inst}) = true → rootBound ≤ objective {inst} := by decide +kernel",
        "theorem witnessed : ∀ p, best = some p → valid p := by",
        "  intro p h",
        "  unfold best at h",
        "  cases h",
    ]
    if witness:
        lines += ["  unfold valid", "  decide +kernel"]
    lines += [
        "theorem safe : Frontier.Safe objective valid active best :=",
        "  Queue.Invariant.safe preservation.1 mapped witnessed",
        "theorem remaining : ∀ x, valid x → Queue.live target.queue (coords x) = true → rootBound ≤ objective x := by",
        "  intro x",
        destruct,
        f"  exact prices {places}",
        "theorem known : ∀ p, best = some p → rootBound ≤ objective p := by",
        "  intro p h",
        "  unfold best at h",
        "  cases h",
    ]
    if witness:
        lines += ["  decide +kernel"]
    lines += [
        "theorem globalBound : Regions.Bound objective valid rootBound :=",
        "  preservation.1.bound reportedBound",
    ]
    names += ["mapped", "coverAll", "prices", "witnessed", "safe", "remaining", "known", "globalBound"]
    if info["exit"] == "partial":
        lines += [
            "theorem paused : target.stopped = some true ∧ 0 < rank target.queue ∧",
            "    target.best = best.map (fun p => (coords p,objective p)) ∧",
            "    Queue.lower target.queue target.best = some rootBound ∧",
            "    Frontier.Correct objective valid True (.partialBound best active rootBound) :=",
            "  Queue.Invariant.paused preservation.1 (by decide +kernel) (by decide +kernel) mapped reportedBound witnessed",
        ]
        lines += [
            "theorem checkedPause : ∃ t, Queue.run program limit startState steps = some t ∧",
            "    t.used ≤ limit ∧ t.stopped = some true ∧ 0 < rank t.queue ∧",
            "    t.best = best.map (fun p => (coords p,objective p)) ∧",
            "    Queue.lower t.queue t.best = some rootBound ∧",
            "    Frontier.Correct objective valid True (.partialBound best (Queue.Active valid coords t) rootBound) :=",
            "  ⟨target, checkedRun, charged.2, paused⟩",
        ]
        names += ["paused", "checkedPause"]
    else:
        lines += [
            "theorem closedByRun : ∃ p, valid p ∧ target.best = some (coords p, objective p) ∧",
            "    Regions.Bound objective valid (objective p) := by",
            "  have h := Queue.Invariant.closed (s := target) (lim := limit) preservation.1 (by decide +kernel)",
            "  rw [mapped] at h",
            "  obtain ⟨p,hp,hx,hc,le⟩ := h",
            "  exact ⟨p,hp,by rw [mapped,hx,hc]; rfl, hc.symm ▸ le⟩",
            f"theorem completed : target.stopped = some false ∧ valid {witness} ∧",
            f"    Regions.Bound objective valid (objective {witness}) := by",
            f"  have eq : objective {witness} = rootBound := by decide +kernel",
            f"  exact ⟨by decide +kernel, witnessed {witness} rfl, eq.symm ▸ globalBound⟩",
        ]
        names += ["closedByRun", "completed"]


def generate(current, execution):
    lines, names, info, layout, witness, ledger = encode(current, execution)
    region_src, region_names, goals = box_trace.generate(current, execution, info["unit"])
    statements(lines, names, info, layout, witness, ledger)
    audits = "".join(f"run_cmd ORProof.audit `{n}\n" for n in names)
    code = "import ORProof.QueueSound\n" + region_src + "\n".join(lines) + "\n" + audits
    info["counts"] = dict(Counter(g["op"] for g in goals))
    info["goals"] = goals
    return code, region_names + names, info


def certify(current, execution, text=None):
    require(
        len(current.analysis.contract.guarantees) == 1 and current.analysis.guarantee.kind == "optimal",
        "E_CAPABILITY",
        "/contract",
        "one optimality goal for bounded search",
        "other guarantee",
    )
    if text is not None:
        from core.program import lower
        from frontends.program_text import parse

        require(
            kernel.digest(text) == current.sources["program"]["sha256"]
            and lower(
                current.instance.problem, loads(text) if text.lstrip().startswith("{") else parse(text)[0]
            ).id == current.revision.program.id,
            "E_EVIDENCE",
            "/program",
            "pinned source of the current search",
            "mismatch",
        )
    code, names, info = generate(current, execution)
    built = kernel.lake(kernel.ROOT, "build", "ORProof.QueueSound")
    require(not built.returncode, "E_KERNEL", "/queue", "compiled queue semantics", built.stdout[-600:])
    status, axs, log = kernel.check_module(kernel.ROOT, code, names)
    require(
        status == "accepted" and set(axs) == set(names),
        "E_KERNEL",
        "/queue",
        "all execution and mathematical declarations",
        [status, log[-800:]],
    )
    files = (
        "ORProof/QueueSound.lean",
        "ORProof/Queue.lean",
        "ORProof/Frontier.lean",
        "ORProof/Loop.lean",
        "ORProof/Regions.lean",
        "ORProof/Audit.lean",
        "queue_proof.py",
        "box_trace.py",
        "analysis.py",
        "../core/search/boxes.py",
        "../core/search/intervals.py",
        "../core/program/search.py",
    )
    info.update(
        module=kernel.digest(code),
        axioms=axs,
        family="open",
        source_binding="host_typed_cfg",
        interpreter_family="open",
        resource_cost="open",
        sources={p: kernel.digest((kernel.ROOT / p).read_text(encoding="utf8")) for p in files},
        subject=current.revision.program.bind(current.analysis).id,
        revision=current.id,
        conclusion={
            "solution": "optimal",
            "infeasible": "infeasible",
            "partial": "feasible" if info["incumbent"] is not None else "unknown",
        }[info["exit"]],
    )
    return info
