"""Translate committed descent prefixes, final samples and remaining obligations to Lean."""
from core.math import scalar
from core.revision import require
from core.search.boxes import Ledger
from core.search.neighborhood import HammingOne
from formal import enclosure
from formal.analysis import Encoder, Number
from formal.expected import Expectations


HEADER = """import ORProof.Neighborhood
import ORProof.Audit
open ORProof.Reversal ORProof.Descent
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
"""
LIBRARY = ["ORProof.Descent.Plan."+name for name in (
    "best","correct","exhausted","sufficient","noImprovement","remaining","residualIff",
    "recorded","revision","beginRun","commit","finish","nonworse","samePick","priceOrder"
)]


def pairs(xs):
    return "["+", ".join(f"({i}, {j})" for i,j in xs)+"]"


def prices(frame):
    rows = ", ".join(f"(({i}, {j}), {v})" for (i,j),v in frame["prices"])
    return f"({frame['center']}, [{rows}])"


class Tour:
    header = HEADER
    library = ["ORProof.Reversal."+name for name in ("moves_iff","preservesTour","optimal_iff")]
    point = "List Nat"
    action = "(Nat × Nat)"
    prices = staticmethod(prices)
    link = "optimal_iff"

    def __init__(self, d, start):
        self.d, self.start = d, start
        self.local = f"localMin metric {len(start)} observed.point"

    def initialize(self, data, theorem, first):
        d, start, n = self.d, self.start, len(self.start)
        data("matrix","List Int",str(list(d)))
        data("start","List Nat",str(start))
        data("metric","Distance",f"fun i j => if i < {n} ∧ j < {n} then (matrix[i * {n} + j]?).getD 0 else 0")
        theorem("nonnegative","∀ i j, 0 ≤ metric i j",f"""by
  have finite : ∀ i j : Fin {n}, 0 ≤ metric i.val j.val := by decide +kernel
  intro i j
  by_cases hi : i < {n}
  · by_cases hj : j < {n}
    · exact finite ⟨i,hi⟩ ⟨j,hj⟩
    · simp [metric,hj]
  · simp [metric,hi]""")
        data("original","Plan (List Nat) (Nat × Nat)",f"plan metric {n} nonnegative")
        theorem("initial",f"tour {n} start ∧ cost metric start = {first['cost']}","by unfold tour; decide +kernel")

    def transition(self, frame, nxt):
        return f"cost metric {nxt['center']} = {nxt['cost']}"

    def finish(self, theorem, frame):
        pass


class Coordinates:
    header = HEADER.replace("ORProof.Neighborhood","ORProof.Hamming")
    library = ["ORProof.Hamming."+name for name in ("near","zero","cover","optimal_iff")] + [
        "ORProof.Descent.Guarded.minimum_iff","ORProof.Descent.Guarded.strict","ORProof.Enclosure.Model.sound"]
    point = "List Int"
    action = "(Nat × Int)"
    local = "originalGoal observed.point"
    link = "(domainLink _ contractOK.valid)"

    def __init__(self, instance, start, run):
        layout = HammingOne.bind(instance)
        ledger = Ledger(instance)
        self.start = layout.pack(start)
        self.bounds = ledger.root.box
        self.sign = 1 if ledger.minimize else -1
        # A second translator addresses the named slots directly. Require
        # agreement with the interval model on every list, not only the trace.
        scalar_model = Encoder(instance,start)
        offset = 0
        for name, var in scalar_model.variables.items():
            vector = isinstance(var,tuple)
            width = len(var) if vector else 1
            slots = tuple(Number(f"(xs[{i}]?.getD (0 : Int))") for i in range(offset,offset+width))
            scalar_model.variables[name] = slots if vector else slots[0]
            offset += width
        objective = scalar_model.emit(instance.problem.objective)
        self.scale = objective.denominator
        self.value = objective.numerator
        self.pred = " && ".join(scalar_model.emit(t) for t in instance.problem.constraints) or "true"
        self.assumptions = " && ".join(scalar_model.emit(t) for t in instance.problem.assumptions) or "true"
        self.model = enclosure.model(ledger,Encoder(instance,start),self.scale)
        require(self.bounds == tuple(axis[2:] for axis in layout.axes),
                "E_ENCODING","/axes","same coordinate bounds","mismatch")
        for point, frame in [(start,run["frames"][0]), (run["point"],run["frames"][-1])]:
            require(instance.evaluate(point).feasible and
                    ledger.layout.unpack(frame["center"]) == point and layout.pack(point) == frame["center"],
                    "E_EVIDENCE","/point","original named coordinates","mismatch")

    def scaled(self, v):
        q = scalar("Rat",v,"/price") * self.scale
        require(q.denominator == 1,"E_ENCODING","/price","exact integer scale",v)
        return q.numerator

    def initialize(self, data, theorem, first):
        data("model","ORProof.Enclosure.Model",self.model)
        data("bounds","ORProof.Queue.Box",pairs(self.bounds))
        data("start",self.point,str(self.start))
        data("original",f"Plan ({self.point}) {self.action}","(ORProof.Hamming.space model bounds).plan")
        theorem("initial",f"ORProof.Hamming.valid model bounds start = true ∧ "
                f"ORProof.Enclosure.eval start model.cost = {self.scaled(first['cost'])}")
        data("rawCost","List Int → Int",f"fun xs => {self.value}")
        data("rawChecks","List Int → Bool",f"fun xs => {self.pred}")
        data("maximize","Bool",str(self.sign < 0).lower())
        data("scale","Nat",str(self.scale))
        theorem("staticFacts",f"0 < scale ∧ ({self.assumptions}) = true")
        theorem("costAgrees","∀ x, ORProof.Enclosure.eval x model.cost = rawCost x","fun _ => rfl")
        theorem("checksAgree","∀ x, ORProof.Enclosure.accepts x model.constraints = rawChecks x","fun _ => rfl")
        theorem("directionAgrees","model.maximize = maximize","rfl")
        data("originalGoal","List Int → Prop","fun x => ∀ y, (ORProof.Queue.contains bounds y && "
             "rawChecks y) = true → ORProof.Hamming.distance x y ≤ 1 → "
             "if maximize then rawCost y ≤ rawCost x else rawCost x ≤ rawCost y")
        theorem("domainLink","∀ x, original.feasible x → (original.minimum x ↔ originalGoal x)",
                """by
  intro x h
  have hx : ORProof.Hamming.valid model bounds x = true := h
  have equiv := ORProof.Hamming.optimal_iff hx
  simp only [ORProof.Hamming.localOne, ORProof.Hamming.valid, costAgrees, checksAgree, directionAgrees] at equiv
  exact equiv""")

    def prices(self, frame):
        rows = []
        for (a,v),ok in zip(frame["prices"],frame["feasible"],strict=True):
            cost = self.sign*self.scaled(v if ok else frame["cost"])
            rows.append(f"({tuple(a)}, ({cost} : Int) - (model.annotate bounds).dual)")
        return f"({frame['center']}, [{', '.join(rows)}])"

    def proposals(self, frame, actions):
        rows = [f"({tuple(a)}, {str(ok).lower()}, {self.scaled(v)})"
                for (a,v),ok in zip(frame["prices"],frame["feasible"],strict=True)]
        return f"ORProof.Hamming.readings model bounds {frame['center']} {actions} = [{', '.join(rows)}]"

    def transition(self, frame, nxt):
        return (f"ORProof.Enclosure.eval {nxt['center']} model.cost = {self.scaled(nxt['cost'])} ∧ " +
                self.proposals(frame,"kept"))

    def finish(self, theorem, frame):
        theorem("lastProposals",self.proposals(frame,"seen"))
        theorem("validExit","ORProof.Hamming.valid model bounds observed.point = true","contractOK.valid")


def generate(d, start, policy, run, parts):
    return _generate(Tour(d,start),policy,run,parts)


def generate_coordinates(instance, start, policy, run, parts):
    return _generate(Coordinates(instance,start,run),policy,run,parts)


def _generate(domain, policy, run, parts):
    checks = Expectations()
    chunks,names = [domain.header],LIBRARY + domain.library
    point, action = domain.point,domain.action
    checks.library.update(names)

    def data(name,kind,value):
        checks.data(name,kind,value)
        chunks.append(f"def {name} : {kind} := {value}\n")

    def theorem(name,statement,body="by decide +kernel"):
        checks.theorem(name,statement)
        chunks.append(f"theorem {name} : {statement} := {body}\n")
        names.append(name)

    def mark(stage):
        parts.mark(stage,chunks,names,checks)

    xs,b = policy["order"],policy["budget"]
    frames = run["frames"]
    last = frames[-1]
    domain.initialize(data, theorem, frames[0])
    mark("instance")

    data("kept",f"List {action}",pairs(xs))
    theorem("survivors","∀ a ∈ kept, a ∈ original.actions")
    theorem("uniqueMoves","kept.Nodup")
    data("policy",f"Plan ({point}) {action}","original.revise kept survivors")
    theorem("roundPrice","""∀ x,
    original.price x (original.pick x original.actions) ≤ original.price x (policy.pick x kept) ∧
    ((∀ a, original.pick x original.actions = some a → a ∈ kept) →
      original.price x (original.pick x original.actions) = original.price x (policy.pick x kept))""",
            """by
  intro x
  unfold policy
  rw [original.samePick]
  exact original.priceOrder x kept original.actions survivors""")
    theorem("allBudgets","""∀ x b, original.feasible x →
    original.Revision kept survivors x b (policy.run (policy.rounds b) x)""",
            "fun x b hx => original.revision kept survivors x b hx")
    theorem("prefix0","policy.Committed start start [] []","policy.beginRun start")
    mark("order")

    moves,rows = [],[]
    for i,frame in enumerate(frames[:-1]):
        j = i+1
        curr,nxt = frame["center"],frames[j]["center"]
        a = tuple(frame["chosen"])
        row = domain.prices(frame)
        theorem(f"choice{j}",f"""policy.pick {curr} kept = some {a} ∧
    policy.move {curr} {a} = {nxt} ∧ policy.readings {curr} kept = {row} ∧
    {domain.transition(frame,frames[j])}""")
        moves.append(a)
        rows.append(row)
        prior_moves,prior_rows = (f"moves{i}",f"rows{i}") if i else ("[]","[]")
        data(f"moves{j}",f"List {action}",f"{prior_moves} ++ [{a}]")
        data(f"rows{j}",f"List ({point} × List ({action} × Int))",f"{prior_rows} ++ [{row}]")
        theorem(f"prefix{j}",f"policy.Committed start {nxt} moves{j} rows{j}",
                f"policy.commit prefix{i} choice{j}.1 choice{j}.2.1 choice{j}.2.2.1")
        mark(f"commit{j}")

    closed = str(run["closed"]).lower()
    rounds = b//len(xs) if xs else 1
    k = rounds-len(moves)
    require(k >= 0,"E_EVIDENCE","/moves","within budget","exceeded")
    data("observed",f"Result ({point}) {action}",f"⟨{last['center']}, {pairs(moves)}, {closed}⟩")
    data("seen",f"List {action}",pairs([a for a,_ in last["prices"]]))
    data("pending",f"List {action}",pairs(run["pending"]))
    theorem("lastRound",f"""policy.rounds {b} = observed.moves.length + {k} ∧
    (({k} = 0 ∧ observed.closed = false) ∨
      (0 < {k} ∧ observed.closed = true ∧ policy.pick observed.point kept = none)) ∧
    policy.lastScan {b} observed = seen ∧
    policy.readings observed.point seen = {domain.prices(last)} ∧
    original.missing seen = pending ∧ policy.charged {b} observed = {run['used']}""")
    record = "["+", ".join([*rows,domain.prices(last)])+"]"
    theorem("checkedRun",f"""policy.run (policy.rounds {b}) start = observed ∧
    policy.record start {b} observed = {record} ∧
    Plan.entries (policy.record start {b} observed) = {run['used']}""",f"""by
  obtain ⟨len,exit,scan,read,_,bill⟩ := lastRound
  obtain ⟨ran,logs⟩ := policy.finish prefix{len(moves)} len exit
  refine ⟨ran,?_,(policy.recorded _ _ _).trans bill⟩
  change policy.record start {b} observed = _ at logs
  rw [← read,← scan]
  exact logs""")
    theorem("contractOK",f"original.Revision kept survivors start {b} observed",
            f"by rw [← checkedRun.1]; exact allBudgets start {b} initial.1")
    domain.finish(theorem,last)
    if run["witness"] is not None:
        witness = tuple(run["witness"])
        theorem("found",f"policy.pick observed.point seen = some {witness}")
        theorem("refuted",f"""policy.cost (policy.move observed.point {witness}) < policy.cost observed.point ∧
    ¬policy.minimum observed.point ∧ ¬{domain.local}""",f"""by
  have hit := contractOK.witness {witness}
    ((congrArg (policy.pick observed.point) lastRound.2.2.1).trans found)
  exact ⟨hit.1,hit.2.1,fun h => hit.2.2 ({domain.link}.mpr h)⟩""")
    else:
        theorem("clean","policy.pick observed.point seen = none")
        theorem("remaining",f"{domain.local} ↔ original.clear observed.point pending",
                f"""by
  have h : original.clear observed.point seen := (policy.noImprovement _ _).mp clean
  have exactSet := original.residualIff _ _ h
  rw [lastRound.2.2.2.2.1] at exactSet
  exact {domain.link}.symm.trans exactSet""")
        if run["closed"]:
            theorem("revisedLocal","policy.minimum observed.point","contractOK.done rfl")
        if not run["pending"]:
            theorem("originalLocal",f"{domain.local}",
                    "remaining.mpr (by simp [Plan.clear,pending])")
    mark("exit")
    chunks.extend(f"run_cmd ORProof.audit `{n}\n" for n in names)
    return checks.attach("".join(chunks),names)
