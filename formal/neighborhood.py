"""Translate committed descent prefixes, final samples and remaining obligations to Lean."""
from core.revision import require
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
)] + ["ORProof.Reversal."+name for name in ("moves_iff","preservesTour","optimal_iff")]


def pairs(xs):
    return "["+", ".join(f"({i}, {j})" for i,j in xs)+"]"


def prices(frame):
    rows = ", ".join(f"(({i}, {j}), {v})" for (i,j),v in frame["prices"])
    return f"({frame['center']}, [{rows}])"


def generate(d, start, policy, run, parts):
    checks = Expectations()
    chunks,names = [HEADER],LIBRARY.copy()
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

    n = len(start)
    xs,b = policy["order"],policy["budget"]
    frames = run["frames"]
    last = frames[-1]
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
    theorem("initial",f"tour {n} start ∧ cost metric start = {frames[0]['cost']}","by unfold tour; decide +kernel")
    mark("instance")

    data("kept","List (Nat × Nat)",pairs(xs))
    theorem("survivors","∀ a ∈ kept, a ∈ original.actions")
    theorem("uniqueMoves","kept.Nodup")
    data("policy","Plan (List Nat) (Nat × Nat)","original.revise kept survivors")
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
        row = prices(frame)
        theorem(f"choice{j}",f"""policy.pick {curr} kept = some {a} ∧
    policy.move {curr} {a} = {nxt} ∧ policy.readings {curr} kept = {row} ∧
    cost metric {nxt} = {frames[j]['cost']}""")
        moves.append(a)
        rows.append(row)
        prior_moves,prior_rows = (f"moves{i}",f"rows{i}") if i else ("[]","[]")
        data(f"moves{j}","List (Nat × Nat)",f"{prior_moves} ++ [{a}]")
        data(f"rows{j}","List (List Nat × List ((Nat × Nat) × Int))",f"{prior_rows} ++ [{row}]")
        theorem(f"prefix{j}",f"policy.Committed start {nxt} moves{j} rows{j}",
                f"policy.commit prefix{i} choice{j}.1 choice{j}.2.1 choice{j}.2.2.1")
        mark(f"commit{j}")

    closed = str(run["closed"]).lower()
    rounds = b//len(xs) if xs else 1
    k = rounds-len(moves)
    require(k >= 0,"E_EVIDENCE","/moves","within budget","exceeded")
    data("observed","Result (List Nat) (Nat × Nat)",f"⟨{last['center']}, {pairs(moves)}, {closed}⟩")
    data("seen","List (Nat × Nat)",pairs([a for a,_ in last["prices"]]))
    data("pending","List (Nat × Nat)",pairs(run["pending"]))
    theorem("lastRound",f"""policy.rounds {b} = observed.moves.length + {k} ∧
    (({k} = 0 ∧ observed.closed = false) ∨
      (0 < {k} ∧ observed.closed = true ∧ policy.pick observed.point kept = none)) ∧
    policy.lastScan {b} observed = seen ∧
    policy.readings observed.point seen = {prices(last)} ∧
    original.missing seen = pending ∧ policy.charged {b} observed = {run['used']}""")
    record = "["+", ".join([*rows,prices(last)])+"]"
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
    if run["witness"] is not None:
        witness = tuple(run["witness"])
        theorem("found",f"policy.pick observed.point seen = some {witness}")
        theorem("refuted",f"""policy.cost (policy.move observed.point {witness}) < policy.cost observed.point ∧
    ¬policy.minimum observed.point ∧ ¬localMin metric {n} observed.point""",f"""by
  have hit := contractOK.witness {witness}
    ((congrArg (policy.pick observed.point) lastRound.2.2.1).trans found)
  exact ⟨hit.1,hit.2.1,fun h => hit.2.2 (optimal_iff.mpr h)⟩""")
    else:
        theorem("clean","policy.pick observed.point seen = none")
        theorem("remaining",f"localMin metric {n} observed.point ↔ original.clear observed.point pending",
                """by
  have h : original.clear observed.point seen := (policy.noImprovement _ _).mp clean
  have exactSet := original.residualIff _ _ h
  rw [lastRound.2.2.2.2.1] at exactSet
  exact optimal_iff.symm.trans exactSet""")
        if run["closed"]:
            theorem("revisedLocal","policy.minimum observed.point","contractOK.done rfl")
        if not run["pending"]:
            theorem("originalLocal",f"localMin metric {n} observed.point",
                    "remaining.mpr (by simp [Plan.clear,pending])")
    mark("exit")
    chunks.extend(f"run_cmd ORProof.audit `{n}\n" for n in names)
    return checks.attach("".join(chunks),names)
