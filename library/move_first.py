"""Instantiate the two-stage list scheduling proof from a typed program and its host."""
import argparse
import json
from pathlib import Path
import sys

from core.math import Diagnostic, Vector, identity, load
from core.program import lower
from formal.indexed import expr, require
from formal.kernel import ROOT, digest
from formal.loops import check_generated
from frontends.analysis import inputs
from frontends.program_text import parse

RULE = "orproof.move-first.v1"
UNSAVED = object()

# Every reachable block and outgoing edge is accounted for. The proof interprets
# the two back edges separately and inlines the pure two-argument helper.
MAIN = (
    ("state", 1), ("if", 2, 3), ("return", -1), ("state", 4), ("state", 5),
    ("state", 6), ("let", 7), ("state", 8), ("state", 9), ("while", 10, 13),
    ("if", 11, 12), ("update", 9), ("update", 9), ("while", 14, 22),
    ("state", 15), ("if", 16, 17), ("update", 19), ("if", 18, 19), ("update", 19),
    ("call", 20), ("choose", 21), ("update", 13), ("return", -1),
)
HELPER = (("if", 1, 2), ("return", -1), ("return", -1))


def _shape(program, task):
    c, model = task.contract, task.computation
    q = c.problem
    require((c.scope, c.actions, c.stop, c.steps) == ("family", "all", "solution", None)
            and [(g.kind, g.reference) for g in c.guarantees] == [("ratio", "lower")],
            "/contract", "single lower-bound ratio on all complete family executions", c.id)
    require(model.stream is None and not model.oracles
            and {(o.field, o.when, o.granularity) for o in model.observations}
            == {("n", "start", "whole"), ("p", "start", "whole")}
            and all(v is None for _, v in model.limits), "/analysis", "offline without limits", model.id)
    vector = Vector("n", "Nat")
    require([(x.name, x.kind) for x in q.params] == [("n", "Nat"), ("p", vector)]
            and [(x.name, x.kind, x.domain) for x in q.decisions] == [("m", vector, (0, 1))]
            and not q.assumptions and not q.constraints and q.direction == "minimize",
            "/problem", "natural durations, binary assignment, unconstrained minimization", q.id)
    require(len(program.procedures) == 2, "/procedures", "main and one helper", len(program.procedures))
    main, helper = program.procedures
    require(not main.params and not main.requires and not main.ensures and main.result is None
            and helper.params == (("@0", "Nat"), ("@1", "Nat")) and helper.result == "Nat",
            "/procedures", "plain main and binary natural helper", helper.params)
    for proc, expected in ((main, MAIN), (helper, HELPER)):
        require(proc.entry == 0 and proc.decreases is None and len(proc.blocks) == len(expected),
                "/procedures", "nonrecursive two-stage control flow", proc.name)
        for block, edge in zip(proc.blocks, expected):
            actual = (block.op, block.next, block.alternate)
            require(actual == (edge if len(edge) == 3 else (*edge, -1)), block.path, edge, actual)
    b = main.blocks
    for i, slot, size in ((0, "@0", "n"), (3, "@1", "2"), (4, "@2", None), (5, "@3", None),
                          (6, "@4", None), (7, "@5", None), (8, "@6", None), (14, "@7", None)):
        name, _, extent = b[i].args
        got = expr(extent, {"n": "n"}) if extent else None
        require((name, got) == (slot, size), b[i].path, (slot, size), (name, got))
    for i, slots in ((11, ("@5", "@6")), (12, ("@6",)), (16, ("@7",)), (18, ("@7",)),
                     (21, ("@0", "@1", "@2"))):
        targets = tuple(x[0] for x in b[i].args)
        require(targets == slots and all((idx is not None) == (name in ("@0", "@1"))
                                         for name, idx, _ in b[i].args), b[i].path, slots, targets)
    for i in (2, 22):
        require(len(b[i].args) == 1 and b[i].args[0][0] == "m", b[i].path, "single assignment", i)
    dest, callee, _, recursive = b[19].args
    require((dest, callee, recursive) == ("@8", helper.name, False), b[19].path, "pure helper", callee)
    slot, extent, _, _, fallback = b[20].args
    require(slot == "@3" and not fallback and expr(extent, {}) == "2",
            b[20].path, "two machines without fallback", slot)
    return b, helper


def _head(block, slot, counter):
    guard, invariants, rank = block.args
    env = {"n": "n", slot: counter}
    require(len(invariants) == 1, block.path, "one index invariant", len(invariants))
    measure = expr(rank, env, differences={("n", counter)})
    require(measure == f"(n - {counter})", rank.path, "remaining length", measure)
    return expr(guard, env), expr(invariants[0], env), measure


def _definitions(b, helper, contract):
    inputs = {"n": "n", "p": "p"}
    fold = {("p", "k")}
    ref = expr(contract.guarantees[0].bound, inputs, reads=fold)
    obj = expr(contract.problem.objective, dict(inputs, m="m"), reads=fold | {("m", "k")},
               differences={("1", "(m k)")})
    ratio = contract.guarantees[0].amount
    def value(i):
        return expr(b[i].args[1], inputs, reads=fold)

    # The incoming machine slot is overwritten by the choice and never read.
    value(5)
    early = expr(b[1].args[0], inputs)
    empty = expr(b[2].args[0][1], {"@0": "(startState n p).plan"})
    answer = expr(b[22].args[0][1], {"@0": "s.plan"})
    scan_guard, scan_inv, scan_rank = _head(b[9], "@6", "s.k")
    scan_env = {**inputs, "@4": "(threshold n p)", "@5": "s.first", "@6": "s.k"}
    test = expr(b[10].args[0], scan_env, reads={("p", "s.k")})
    hit, stop, skip = (expr(x[2], scan_env) for x in (*b[11].args, *b[12].args))

    h = {"@0": "x", "@1": "y"}
    cond, yes, no = (expr(block.args[0], h) for block in helper.blocks)
    clauses = [expr(t, h) for t in helper.requires]
    clauses.extend(expr(t, dict(h, result="(pick x y)")) for t in helper.ensures)
    helper_goal = " ∧ ".join(clauses) or "True"

    pack_guard, pack_inv, pack_rank = _head(b[13], "@2", "s.i")
    idx = {"@2": "i", "@5": "f"}
    default = expr(b[14].args[1], idx, differences={("i", "0")})
    first = expr(b[15].args[0], idx)
    require(first == "(i = 0)", b[15].path, "zero test before signed subtraction", first)
    front = expr(b[16].args[0][2], idx)
    shifted = expr(b[17].args[0], idx)
    prev = expr(b[18].args[0][2], idx, differences={("i", "0"), ("i", "1")})
    x, y = (expr(arg, {"@1": "s.load"}, reads={("s.load", "0"), ("s.load", "1")})
            for arg in b[19].args[2])
    env = {"@1": "s.load", "@2": "s.i", "@3": "a", "@7": "(job f s.i)", "@8": f"(pick {x} {y})"}
    allowed = expr(b[20].args[2], env, reads={("s.load", "a")})
    expr(b[20].args[3], env, reads={("s.load", "a")})  # Preference must be total.
    plan, load_update, increment = b[21].args

    def update(t):
        return expr(t, {**inputs, **env}, reads={("s.load", "a"), ("p", "(job f s.i)")})

    require(update(plan[1]) == "(job f s.i)" and update(load_update[1]) == "a",
            b[21].path, "writes to selected job and machine", "index")
    return f"""import ORProof.Allocation
import ORProof.Audit
open ORProof.Indexed ORProof.Loop ORProof.Allocation

def lowerBound (n : Nat) (p : Vec) := {ref}
def objective (n : Nat) (p m : Vec) := {obj}
def post (n : Nat) (p m : Vec) :=
  binary n m ∧ {ratio.denominator} * objective n p m ≤ {ratio.numerator} * lowerBound n p ∧
    (lowerBound n p = 0 → objective n p m = 0)
def startState (n : Nat) (p : Vec) : State :=
  ⟨fun _ => {value(0)}, fun _ => {value(3)}, {value(4)}⟩
def startScan (n : Nat) (p : Vec) : Cursor := ⟨{value(7)}, {value(8)}⟩
def threshold (n : Nat) (p : Vec) := {value(6)}
def scanRank (n : Nat) (s : Cursor) := {scan_rank}
def search (n : Nat) (p : Vec) : Machine Cursor Unit Nat where
  safe s := {scan_inv}
  guard s := {scan_guard}
  allowed _ _ := True
  step s _ := if {test} then ⟨{hit}, {stop}⟩ else ⟨s.first, {skip}⟩
  answer s := s.first
def pick (x y : Nat) := if {cond} then {yes} else {no}
def validCall (x y : Nat) := {helper_goal}
def job (f i : Nat) := if {first} then {front} else if {shifted} then {prev} else {default}
def packRank (n : Nat) (s : State) := {pack_rank}
def schedule (n : Nat) (p : Vec) (f : Nat) : Machine State Nat Vec where
  safe s := {pack_inv} ∧ ({pack_guard} → job f s.i < n ∧ (s.i ≠ 0 → 1 ≤ s.i))
  guard s := {pack_guard}
  allowed s a := a < 2 ∧ {allowed}
  step s a := ⟨put s.plan {update(plan[1])} {update(plan[2])},
    put s.load {update(load_update[1])} {update(load_update[2])}, {update(increment[2])}⟩
  answer s := {answer}
def runFamily (n : Nat) (p : Vec) : Prop :=
  if {early} then post n p {empty}
  else Within (search n p)
    (fun f => Within (schedule n p f) (post n p) (packRank n (startState n p) + 1) (startState n p))
    (scanRank n (startScan n p) + 1) (startScan n p)

"""


def generate(program, task):
    subject = program.bind(task)
    b, helper = _shape(program, task)
    source = _definitions(b, helper, task.contract)
    nodes = []

    def theorem(name, statement, proof, path, deps=()):
        nonlocal source
        nodes.append(dict(name=name, formula=statement, path=path, line=source.count("\n") + 1,
                          dependencies=list(deps)))
        source += f"theorem {name} : {statement} := by\n  {proof}\n"

    theorem("referenceOK", "∀ n p m, binary n m → lowerBound n p ≤ objective n p m",
            "intro n p m h; exact reference p h", "/contract/guarantees/0/bound")
    theorem("postOK", "post = quality", "exact rfl", "/contract/guarantees/0")
    theorem("initOK", "∀ n p, startState n p = initial ∧ startScan n p = ⟨0, 0⟩",
            "intro n p; exact ⟨rfl, rfl⟩", b[0].path)
    theorem("scanOK", "search = scan", "exact rfl", b[10].path)
    theorem("callOK", "∀ x y, validCall x y",
            "intro x y; unfold validCall pick; split <;> omega", helper.blocks[0].path)
    theorem("orderOK", "job = front", "exact rfl", b[17].path)
    theorem("permutationOK", "∀ n f, f < n → "
            "(∀ i, i < n → job f i < n ∧ position f (job f i) = i) ∧ "
            "(∀ j, j < n → position f j < n ∧ job f (position f j) = j)",
            "intro n f hf; rw [orderOK]; exact permutation hf", b[14].path, ["orderOK"])
    theorem("choicesOK", "∀ n p f s a, (schedule n p f).allowed s a = (pack n p f).allowed s a",
            "intros; exact rfl", b[20].path, ["callOK"])
    theorem("updateOK", "∀ n p f, (schedule n p f).step = place p f",
            "intros; exact rfl", b[21].path, ["orderOK"])
    theorem("machineOK", "schedule = pack", "exact rfl", b[13].path, ["choicesOK", "updateOK"])
    theorem("ledgerOK", "∀ n p f s a, f < n → s.i < n → accounts n p f s → "
            "accounts n p f ((schedule n p f).step s a)",
            "intro n p f s a hf hi h; rw [updateOK]; exact record hf hi h a",
            b[21].path, ["updateOK", "permutationOK"])
    theorem("monotoneOK", "∀ n p f s a d, s.load d ≤ ((schedule n p f).step s a).load d",
            "intros; rw [updateOK]; exact monotone _ _ _ _ _", b[21].path, ["updateOK"])
    theorem("firstOK", "∀ n p f s a, selected n p f → Ledger n p f s → a < 2 → "
            "let t := (schedule n p f).step s a; "
            "small n p n ∨ 2 * base n p < 3 * t.load 0 ∨ 2 * base n p < 3 * t.load 1",
            "intro n p f s a hf hs ha; rw [updateOK]; exact carried hf hs ha",
            b[16].path, ["scanOK", "monotoneOK", "orderOK"])
    theorem("workOK", "∀ n p f s, f < n → Ledger n p f s → s.i < n → "
            "s.load 0 + s.load 1 + p (job f s.i) ≤ 2 * base n p",
            "intro n p f s hf hs hi; rw [orderOK]; exact remaining hf hs hi",
            b[21].path, ["ledgerOK", "orderOK"])
    theorem("capacityOK", "∀ a b q B z : Nat, q ≤ B → a+b+q ≤ 2*B → z ≤ a+q → z ≤ b+q → "
            "(a = 0 ∨ 3*q ≤ 2*B ∨ 2*B < 3*a ∨ 2*B < 3*b) → 3*z ≤ 4*B",
            "exact capacity", b[20].path)
    theorem("preserveOK", "∀ n p f s a, selected n p f → Inv n p f s → s.i < n → "
            "(schedule n p f).allowed s a → Inv n p f ((schedule n p f).step s a)",
            "intro n p f s a hf hs hi ha; rw [choicesOK] at ha; rw [updateOK]; "
            "exact advance hf hs hi ha.1 ha.2", b[21].path,
            ["choicesOK", "capacityOK", "workOK", "firstOK"])
    theorem("packOK", "∀ n p f, selected n p f → Within (schedule n p f) (post n p) "
            "(packRank n (startState n p) + 1) (startState n p)",
            "intro n p f hf; rw [machineOK, postOK, (initOK n p).1]; exact packSound hf",
            b[13].path, ["machineOK", "postOK", "initOK", "preserveOK"])
    theorem("checkedLoop", "∀ (n : Nat) (p : Vec), (∀ m, binary n m → lowerBound n p ≤ objective n p m) ∧ "
            "(∀ x y, validCall x y) ∧ runFamily n p", """intro n p
  refine ⟨referenceOK n p, callOK, ?_⟩
  unfold runFamily
  split
  · have hz : n = 0 := by omega
    subst n
    rw [postOK, (initOK 0 p).1]
    exact empty p
  · rw [scanOK, (initOK n p).2]
    exact scanSound (by omega) _ (packOK n p)""", "/body", ["referenceOK", "callOK", "scanOK", "packOK"])
    source += "".join(f"run_cmd ORProof.audit `{node['name']}\n" for node in nodes)
    files = ("ORProof/Loop.lean", "ORProof/Indexed.lean", "ORProof/Allocation.lean", "ORProof/Audit.lean",
             "lean-toolchain", "lake-manifest.json", "lakefile.toml", "kernel.py", "loops.py", "indexed.py", "receipts.py",
             "../library/move_first.py", "../core/program/lower.py", "../core/math/terms.py",
             "../core/problem/__init__.py", "../core/contracts/spec.py", "../core/analysis/spec.py",
             "../frontends/program_text.py")
    hashes = {f: digest((ROOT / f).read_text(encoding="utf8")) for f in files}
    scope = dict(rule=RULE, subject=subject.id, task=task.id, contract=task.contract.id, program=program.id,
                 problem=program.problem, domain="family", actions=task.contract.actions, trust=task.trust,
                 computation=task.computation.id,
                 reference=task.reference_id, target_sha256=digest(source), sources=hashes)
    for node in nodes:
        node["id"] = identity("loop-goal.v1", [scope, node["name"], node["formula"], node["dependencies"]])
    return dict(schema="orproof.loop-graph.v1", scope=scope, root="checkedLoop", nodes=nodes), source


def verify(program, task, saved=UNSAVED):
    args = () if saved is UNSAVED else (saved,)
    return check_generated(*generate(program, task), "ORProof.Allocation", *args)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--problem", default="examples/two_machines.json")
    parser.add_argument("--contract", default="examples/analysis/b01.json")
    parser.add_argument("--analysis", default="examples/analysis/offline.json")
    parser.add_argument("--program", default="examples/program/move_first.orp")
    parser.add_argument("--replay-proof")
    args = parser.parse_args()
    try:
        task, _ = inputs(args.problem, args.contract, args.analysis, [])
        program = lower(task.contract.problem, parse(Path(args.program).read_text(encoding="utf8"))[0])
        saved = load(args.replay_proof) if args.replay_proof else UNSAVED
        if type(saved) is dict and saved.get("schema") == "orproof.loop-report.v1":
            saved = saved.get("graph")
        report = verify(program, task, saved)
    except Diagnostic as exc:
        report = dict(status="blocked" if exc.code == "E_ENCODING" else "invalid", diagnostic=exc.record())
    except (OSError, UnicodeError) as exc:
        report = dict(status="invalid", diagnostic=dict(code="E_FILE", reason=str(exc)))
    print(json.dumps(report, ensure_ascii=True, indent=2))
    return int(report["status"] != "kernel_loop_checked")


if __name__ == "__main__":
    sys.exit(main())
