"""Produce a bounded queue replay and a certificate for its actual exit."""
from collections import Counter
from fractions import Fraction
from math import lcm, prod

from core.math import canonical, identity, loads, scalar
from core.program import replay
from core.revision import require
from core.search.boxes import Ledger, MAX_NODES, MAX_WORK
from formal import box_trace, enclosure, kernel
from formal.analysis import Encoder


def seq(items):
    return "[" + ", ".join(items) + "]"


def tuple_of(items):
    return "(" + ", ".join([*items, "()"]) + ")" if items else "()"


def instruction_set(proc, *, decision=False):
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
            if decision and fields[t.value] == "bounded":
                return "(.lt (.lit 0) (.lit 0))"
            if decision and fields[t.value] == "left":
                return "(.lit 0)"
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


def policy_shape(proc, code):
    """Propose a policy for a complete lowered instruction sequence.

    No task or program name participates. Lean checks definitional equality
    to Plan.code independently, including every guard and successor.
    """
    if proc.entry != 0 or len(proc.blocks) != 15:
        return None
    block = proc.blocks[4]
    if block.op != "if":
        return None
    test = block.args[0]
    if test.op != "and" or test.args[1].op != "<":
        return None
    literal = test.args[1].args[1]
    if literal.op != "literal" or type(literal.value) is not int or literal.value < 0:
        return None
    reserve = literal.value
    for tail, index in ((False, "(.lit (0))"), (True, "(.sub .count (.lit (1)))")):
        for last, axis in ((False, ".first"), (True, ".last")):
            expected = seq([
                ".start 1",
                ".loop (.lt (.lit (0)) .count) (.either (.lt (.lit (0)) .mass) (.eq .count (.lit (0)))) .mass 2 14",
                ".test (.both .bounded .closed) 3 4", ".finish",
                f".test (.both .bounded (.lt .left (.lit ({reserve})))) 5 6", ".pause",
                f".focus {index} 7", ".test .empty 8 9", ".exclude 1", ".test .prunable 10 11",
                ".prune 1", ".test (.eq .width (.lit (0))) 12 13", ".visit 1",
                f".split {axis} 1", ".finish",
            ])
            if code == expected:
                return tail, last, reserve
    return None


def policy_theorems(proc, lines, names, info):
    candidate = policy_shape(proc, instruction_set(proc))
    if candidate is None:
        info["policy"] = dict(status="open", scope="ordered_queue_policy")
        return
    tail, last, reserve = candidate
    details = dict(
        scope="ordered_queue_policy", model="normalized_integer_box",
        selection="tail" if tail else "head", split="last" if last else "first",
        reserve=reserve, minimum_safe_reserve=9, host_refinement="open",
    )
    lines += [
        "open ORProof.Queue.Policy",
        f"def plan : Plan := ⟨{str(tail).lower()}, {str(last).lower()}, {reserve}⟩",
        "theorem policyMatches : program = plan.code := by rfl",
        "theorem policyThreshold : ∀ k : Nat, Complete {plan with reserve := k}.code k ↔ 9 ≤ k := by",
        "  intro k",
        "  exact Policy.threshold {plan with reserve := k}",
    ]
    names += ["policyMatches", "policyThreshold"]
    if reserve < 9:
        # A successful instance is compatible with a refuted family claim.
        lines += [
            "theorem policyStranded : NoExit program := by",
            "  rw [policyMatches]",
            "  exact Policy.noExit plan (by decide)",
            f"theorem policyRefuted : ¬Complete program {reserve} := by",
            "  rw [policyMatches]",
            "  exact fun h => (by decide : ¬9 ≤ plan.reserve) ((Policy.threshold plan).mp h)",
        ]
        names += ["policyStranded", "policyRefuted"]
        info["preservation"]["totality"] = "refuted"
        info["policy"] = dict(details, status="refuted", counterexample_steps=12)
        return
    rank = info["preservation"]["initial_rank"]
    step_bound = 8 * rank + 5
    sufficient = 8 * rank + reserve - 4
    lines += [
        f"theorem policyComplete : Complete program {reserve} := by",
        "  rw [policyMatches]",
        "  exact Policy.complete plan (by decide)",
        "theorem policyMinimum : Minimum program := by",
        "  rw [policyMatches]",
        "  exact Policy.needsFive plan (by decide)",
        f"theorem policyRun : Certified intervalModel seed.box limit {reserve} steps target := by",
        "  apply Policy.certify (r₀ := seed) policyComplete _ (by decide) exactLabels checkedRun",
        "  · decide +kernel",
        "  · simp [Well,seed]",
        f"theorem policySteps : target.used ≤ {step_bound} := by",
        "  have h := policyRun.steps",
        f"  have w : weight seed.box = {rank} := by decide +kernel",
        "  rw [w] at h",
        "  exact h",
        f"theorem policySufficient : {sufficient} ≤ limit → target.stopped = some false := by",
        "  intro enough",
        "  apply policyRun.sufficient",
        f"  have w : weight seed.box = {rank} := by decide +kernel",
        "  rw [w]",
        "  omega",
    ]
    names += ["policyComplete", "policyMinimum", "policyRun", "policySteps", "policySufficient"]
    info["preservation"]["totality"] = "lean_policy"
    info["policy"] = dict(
        details, status="proved", minimum_steps=5, step_bound=step_bound,
        sufficient_steps=sufficient, unique_exit=True, prefix_extension=True,
    )


class _WorkLedger(Ledger):
    """Separate the host's per-box interval charges from structural queue operations."""
    def __init__(self, instance):
        self.intervals = []
        self.scanned = 0
        self.focuses = 0
        super().__init__(instance)

    def region(self, box):
        before = self.budget
        result = super().region(box)
        self.intervals.append(before - self.budget)
        return result

    def at(self, index):
        result = super().at(index)
        self.scanned += len(self.pending)
        self.focuses += 1
        return result

    def work(self, execution, machine_limit):
        layout = len(self.root.box) + sum(len(v) for _, v in self.instance.parameters if isinstance(v, tuple))
        children = self.nodes - 1
        total = layout + sum(self.intervals) + children + self.scanned
        limit = MAX_WORK if machine_limit is None else min(machine_limit, MAX_WORK)
        require(
            total == MAX_WORK - self.budget == execution["counts"].get("region_work")
            and len(self.intervals) == self.nodes and total <= limit,
            "E_EVIDENCE", "/counts/region_work", "layout, interval labels, children and scans", total,
        )
        return dict(scope="checked_queue_trace", layout=layout, intervals=self.intervals,
                    children=children, focuses=self.focuses, scanned=self.scanned, total=total,
                    machine_limit=machine_limit, ledger_limit=MAX_WORK, limit=limit, node_limit=MAX_NODES,
                    annotation_bound=self.root.rank, scan_bound=self.focuses*self.root.rank,
                    interval_meter="specialized_expression", max_interval=max(self.intervals))


def work_theorems(lines, names, work):
    lines += [
        "theorem seedWell : Policy.Well seed.box := by",
        "  intro p hp",
        "  exact of_decide_eq_true (List.all_eq_true.mp",
        "    (show seed.box.all (fun i => decide (i.1 ≤ i.2)) = true by decide +kernel) p hp)",
        "theorem queueBalance :",
        "    1 + (introduced steps).length = target.queue.length + transitions steps ∧",
        "    target.queue.length + transitions steps ≤ rank startState.queue ∧",
        "    Work.scans 1 steps ≤ Work.selections steps * rank startState.queue := by",
        "  apply Work.account _ checkedRun",
        "  intro r hr",
        "  simp [startState, initial] at hr",
        "  exact hr.symm ▸ seedWell",
        f"theorem annotationBound : batch.length ≤ {work['annotation_bound']} := by",
        "  have bound := queueBalance.2.1",
        "  rw [← queueBalance.1, rootRank, Nat.add_comm] at bound",
        "  exact bound",
        f"theorem focusCount : Work.selections steps = {work['focuses']} := by decide +kernel",
        f"theorem scanBound : Work.scans 1 steps ≤ {work['scan_bound']} := by",
        "  have bound := queueBalance.2.2",
        "  rw [focusCount, rootRank] at bound",
        "  exact bound",
        f"def intervalCharges : List Nat := {seq(map(str,work['intervals']))}",
        "theorem meterMatches : intervalMeter.checks.predicate = intervalModel.constraints := by rfl",
        f"theorem meterCap : intervalMeter.cap = {work['interval_cap']} := by decide +kernel",
        "theorem chargeAgreement : intervalCharges = batch.map intervalMeter.label := by decide +kernel",
        f"theorem measuredPeak : intervalCharges.foldl max 0 = {work['max_interval']} := by decide +kernel",
        f"theorem regionWork : (introduced steps).length = {work['children']} ∧",
        f"    Work.scans 1 steps = {work['scanned']} ∧ intervalCharges.length = batch.length ∧",
        f"    {work['layout']} + intervalCharges.sum + (introduced steps).length + Work.scans 1 steps = {work['total']} ∧",
        f"    {work['total']} ≤ {work['limit']} ∧ batch.length ≤ {work['node_limit']} := by decide +kernel",
        "theorem workBound : intervalCharges.sum + (introduced steps).length + Work.scans 1 steps + 1 ≤",
        f"    ({work['interval_cap']} + 1 + limit) * weight seed.box := by",
        "  rw [chargeAgreement, ← meterCap]",
        "  exact Work.metered seedWell checkedRun intervalMeter",
    ]
    names += ["seedWell", "queueBalance", "annotationBound", "focusCount", "scanBound", "meterMatches",
              "meterCap", "chargeAgreement", "measuredPeak", "regionWork", "workBound"]


def encode(current, execution, *, decision=False, expected=None):
    task, inst = current.analysis, current.instance
    prog = current.revision.program
    mode = "decision" if decision else "bounded"
    require(
        not current.projection and task.contract.stop == mode and len(prog.procedures) == 1,
        "E_CAPABILITY",
        "/queue",
        f"direct {mode} search",
        task.contract.stop,
    )
    proc = prog.procedures[0]
    code = instruction_set(proc, decision=decision)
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
    require(len(cert["events"]) <= 1024, "E_BUDGET", "/events", "1024 region operations", len(cert["events"]))
    ledger = _WorkLedger(inst)
    if decision:
        require(not partial and task.contract.steps is None and machine_budget is None,
                "E_SCOPE", "/queue", "decision without a step cap", "limited")
        budget = 8 * ledger.root.rank + 5
    else:
        budget = task.contract.steps if machine_budget is None else min(task.contract.steps, machine_budget)
    seed = ledger.layout.unpack(tuple(lo for lo, _ in ledger.root.box))
    layout = Encoder(inst, seed)
    scale = Encoder(inst, seed).emit(inst.problem.objective).denominator
    cardinality = prod(hi - lo + 1 for lo, hi in ledger.root.box)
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
            require(ledger.at(focus).id == step["region"], "E_EVIDENCE", "/focus", "live region", focus)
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
    if expected is not None:
        expected.data("steps","Trace",timed)
        expected.data("target","State",final)
        expected.data("seed","Region",region(ledger.root))
        expected.data("limit","Nat",str(budget))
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
        region_work=ledger.work(x, dict(task.computation.limits).get("region_work")),
        contract_steps=task.contract.steps,
        machine_steps=machine_budget,
        limit=budget,
        steps=used,
        left=0 if decision else budget - used,
        clock_remaining=budget - used,
        remaining=ledger.rank,
        frontier=len(ledger.pending),
        unit=scale,
        normalized_lower=lower,
        direction=inst.problem.direction,
        bounds=prices,
        incumbent=point,
        objective=canonical(ledger.best),
        checked_points=cardinality if cardinality <= 256 else 0,
        domain_size=cardinality,
        enumeration_control=cardinality <= 256,
        status="proved",
        scope=mode+"_queue_execution",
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
    intro = f"  intro {places} _" if size else "  intro _"
    accepts = ("  exact ((Bool.and_eq_true _ _).mp hx).2" if ledger.instance.problem.assumptions
               else "  exact hx")
    model, meter, cap = enclosure.model_and_meter(ledger, layout, info["unit"])
    info["region_work"]["interval_cap"] = cap
    lines += [
        f"abbrev Point := {point_type}",
        f"def valid (p : Point) : Prop := feasible {params} = true",
        f"def objective (p : Point) : Int := {price}",
        f"def coords (p : Point) : List Int := {coords}",
        f"def best : Option Point := {inc}",
        "def batch := seed :: Queue.introduced steps",
        f"def intervalModel : Enclosure.Model := {model}",
        f"def intervalMeter : Work.Meter := {meter}",
        "theorem costAgrees : ∀ p, objective p = intervalModel.value (coords p) := by intro p; rfl",
        f"theorem constraintsAgree : ∀ p : Point, constraintsAt {params} =",
        "    Enclosure.accepts (coords p) intervalModel.constraints := by intro p; rfl",
        "theorem admits : ∀ p, valid p → Enclosure.accepts (coords p) intervalModel.constraints = true := by",
        "  intro p hx",
        "  rw [← constraintsAgree p]",
        accepts,
        f"theorem domainCheck : {forall}feasible {places} = true → "
        f"Queue.contains seed.box (coords {inst}) = true := by",
        intro,
        "  simp [Queue.contains, seed, coords] <;> omega",
        "theorem labelPrices : batch.all intervalModel.covers = true := by decide +kernel",
        "theorem exactLabels : batch.all (fun r => decide (intervalModel.annotate r.box = r)) = true := by decide +kernel",
        # Only reduced inside kernel proofs. Avoid compiling nested projections to executable code.
        f"noncomputable def candidate (r : Region) : Point := {candidate}",
        "theorem leafWitnesses : batch.all (fun r => decide (",
        f"    free r.box = [] → r.empty = false → feasible {candidate_args} = true ∧",
        "    coords (candidate r) = r.box.map Prod.fst ∧ objective (candidate r) = r.dual)) = true := by decide +kernel",
        "theorem checkedLabels : ∀ r ∈ batch, Annotated objective valid coords r := by",
        "  intro r hr",
        "  constructor",
        "  · exact Enclosure.Model.transfer costAgrees admits (List.all_eq_true.mp labelPrices r hr)",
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
    names += ["costAgrees", "constraintsAgree", "admits", "exactLabels", "domainCheck", "labelPrices", "leafWitnesses", "checkedLabels", "preservation",
              "annotationCount", "rootRank", "progressCount"]
    info["preservation"] = dict(
        scope="all_successful_queue_runs_with_valid_annotations",
        transitions=len(ledger.events),
        initial_rank=ledger.root.rank,
        annotations=ledger.nodes,
        labels="lean_interval_model",
        totality="open",
    )
    if info["exit"] == "infeasible":
        lines += [
            "theorem closedEmpty : target.queue = [] ∧ target.best = none ∧ target.stopped = some false := by decide +kernel",
            "theorem emptyByRun : Regions.Empty valid :=",
            "  preservation.1.empty closedEmpty.1 closedEmpty.2.1",
        ]
        names += ["closedEmpty", "emptyByRun"]
        if info["enumeration_control"]:
            lines.append(f"theorem noSolution : {forall}feasible {places} = false := by decide +kernel")
            names.append("noSolution")
        return
    lines += [
        f"def rootBound : Int := ({info['normalized_lower']})",
        "def active := Queue.Active valid coords target",
        "theorem mapped : target.best = best.map (fun p => (coords p, objective p)) := by decide +kernel",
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
    names += ["mapped", "witnessed", "safe", "known", "globalBound"]
    if info["enumeration_control"]:
        lines += [
            f"theorem coverAll : {forall}feasible {places} = true → "
            f"(Queue.live target.queue (coords {inst}) = true{prior}) := by decide +kernel",
            f"theorem prices : {forall}feasible {places} = true → "
            f"Queue.live target.queue (coords {inst}) = true → rootBound ≤ objective {inst} := by decide +kernel",
            "theorem remaining : ∀ x, valid x → Queue.live target.queue (coords x) = true → rootBound ≤ objective x := by",
            "  intro x",
            destruct,
            f"  exact prices {places}",
        ]
        names += ["coverAll", "prices", "remaining"]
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
    if info["enumeration_control"]:
        region_src, region_names, goals = box_trace.generate(current, execution, info["unit"])
    else:
        region_src = "\n".join(box_trace.point_model(current.instance, layout, info["unit"])) + "\n"
        region_names, goals = [], []
    statements(lines, names, info, layout, witness, ledger)
    lines += [
        "theorem generatedTrace : Queue.Exec.drive intervalModel program limit limit",
        f"    (initial (intervalModel.annotate seed.box) {current.revision.program.procedures[0].entry}) =",
        "    some (steps,target) := by",
        "  have h : intervalModel.annotate seed.box = seed :=",
        "    of_decide_eq_true (List.all_eq_true.mp exactLabels seed (by simp [batch]))",
        "  rw [h]",
        "  apply Queue.Exec.drive_iff.mpr",
        "  refine ⟨?_,checkedRun,by decide +kernel,?_⟩",
        "  · intro r hr",
        "    exact (of_decide_eq_true (List.all_eq_true.mp exactLabels r (List.mem_cons_of_mem _ hr))).symm",
        "  · simpa [startState,initial,charged.1] using charged.2",
    ]
    names += ["generatedTrace","ORProof.Queue.Exec.drive_iff"]
    work_theorems(lines, names, info["region_work"])
    policy_theorems(current.revision.program.procedures[0], lines, names, info)
    audits = "".join(f"run_cmd ORProof.audit `{n}\n" for n in names)
    code = "import ORProof.PolicyThreshold\nimport ORProof.QueueWork\nimport ORProof.QueueExec\n" + region_src + "\n".join(lines) + "\n" + audits
    counts = Counter(row["op"] for row in ledger.events)
    if ledger.pending:
        counts["pending" if info["exit"] == "partial" else "finish"] = len(ledger.pending)
    info["counts"] = dict(counts)
    info["goals"] = goals
    info["annotation_checks"] = dict(
        agreement=["costAgrees", "constraintsAgree", "admits"],
        labels=["exactLabels", "labelPrices", "leafWitnesses"],
        invariant=["domainCheck", "checkedLabels", "preservation"],
    )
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
    built = kernel.lake(kernel.ROOT, "build", "ORProof.PolicyThreshold", "ORProof.QueueWork", "ORProof.QueueExec")
    require(not built.returncode, "E_KERNEL", "/queue", "compiled queue semantics", built.stdout[-600:])
    status, axs, log = kernel.audited_module(kernel.ROOT, code, names)
    require(
        status == "accepted" and set(axs) == set(names),
        "E_KERNEL",
        "/queue",
        "all execution and mathematical declarations",
        [status, log[-800:]],
    )
    files = (
        "ORProof/QueueExec.lean",
        "ORProof/QueueSource.lean",
        "ORProof/SourceWitness.lean",
        "ORProof/PolicyThreshold.lean",
        "ORProof/QueueWork.lean",
        "ORProof/PolicyTotal.lean",
        "ORProof/Policy.lean",
        "ORProof/BoxPolicy.lean",
        "ORProof/Enclosure.lean",
        "enclosure.py",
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
        "../core/program/cost.py",
        "../core/program/runtime.py",
    )
    info.update(
        module=kernel.digest(code),
        axioms=axs,
        family="open",
        source_binding="host_typed_cfg",
        execution_theorem="generatedTrace",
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
