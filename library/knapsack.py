"""Compare a checked DP table and a box proof on one 0-1 knapsack contract."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

from core.math import Diagnostic, Vector, canonical, elaborate, fields, identity, load
from core.program import lower, replay, run
from formal.indexed import require
from formal.kernel import ROOT, audited_module, build, check_module, digest, lake
from frontends.analysis import inputs
from frontends.program_text import parse
from library import table_program

SCHEMA = "orproof.knapsack-comparison.v1"
REPORT = "orproof.knapsack-report.v1"
FAMILY = ("dpRows", "splitLast", "upper", "prefixUnchanged", "appendBit", "witness", "optimal", "solve",
          "backtrackStep", "backtrackPrefix", "backtrackOptimal", "entryLocal", "takeAddress", "flatSpec",
          "flatRows", "backwardPreserves", "recovered", "resultTrace", "runOptimal", "matchesRun")
LOOPS = ("addresses", "unchanged", "written", "computed", "unique", "checkedWrites", "covered", "complete")
THEOREMS = (["ORProof.Knapsack." + name for name in FAMILY] +
            ["ORProof.TableLoop." + name for name in LOOPS])
NAMES = THEOREMS + ["rowsOK", "recoveryOK", "backtrackOK", "solutionOK", "loopAgreement", "writesOK"]
UNSAVED = object()


def _model(instance):
    p = instance.problem
    vector = Vector("n", "Nat")
    env = {"n": "Nat", "capacity": "Nat", "w": vector, "v": Vector("n", "Int")}
    require({d.name: d.kind for d in p.params} == env and not p.assumptions and
            [(d.name, d.kind, d.domain) for d in p.decisions] == [("x", vector, (0, 1))],
            "/problem", "binary selection, natural weights and signed values", p.id)
    env["x"] = vector

    def total(name):
        return ["sum", "i", "n", ["*", ["at", name, "i"], ["at", "x", "i"]]]

    require(p.constraints == (elaborate(["<=", total("w"), "capacity"], env),)
            and p.direction == "maximize" and p.objective == elaborate(total("v"), env),
            "/problem", "one capacity constraint and total value objective", p.id)
    checked = p.bind({k: canonical(v) for k, v in instance.parameters})
    require(checked.id == instance.id, "/data", checked.id, instance.id)
    return dict(checked.parameters)


def _table(program, execution, data, writes=None):
    """Recover actual writes, including their order, from a newly executed trace."""
    n, stride = data["n"], data["capacity"] + 1
    proc = program.procedures[0]
    arrays = {i: b.args for i, b in enumerate(proc.blocks) if b.op == "state" and b.args[2] is not None}
    require(len(program.procedures) == 1 and arrays, "/table", "local flat DP table", program.id)
    index = min(arrays)
    slot, init, length = arrays[index]
    require(init.evaluate(data) == 0 and length.evaluate(data) == (n + 1) * stride,
            "/table", "zero-filled (n+1) by (capacity+1) array", index)
    values = []
    for e in execution["trace"]:
        if e["block"] == index:
            require(not values and e["depth"] == 1, "/table", "one table allocation", index)
            values = [0] * stride
        for dest, pos, value in e.get("assignments", ()):
            if dest == slot:
                require(values and pos == len(values) and type(value) is int,
                        "/table/write", len(values), pos)
                values.append(value)
                if writes is not None:
                    writes.append([pos, value])
    require(len(values) == (n+1)*stride, "/table/writes", n*stride, len(values)-stride)
    return values


def first_error(data, values):
    stride = data["capacity"] + 1
    for i in range(data["n"] + 1):
        for c in range(stride):
            old = (i-1)*stride + c
            expected = values[old] if i else 0
            if i and data["w"][i-1] <= c:
                expected = max(expected, values[old-data["w"][i-1]] + data["v"][i-1])
            actual = values[i*stride + c]
            if actual != expected:
                return dict(row=i, capacity=c, expected=expected, actual=actual)
    return None


def _usage(program, execution, data):
    """Read the capacity accumulator at each descending row of a replayed table run.

    Locate the slot by the typed invariant, never by a local name or a fixed PC.
    Other table implementations can still certify their point without a trace claim.
    """
    blocks = program.procedures[0].blocks
    sites = {(pc, inv.args[0].value) for pc, b in enumerate(blocks)
             if b.op == "while" and b.args[2].op == "global"
             for inv in b.args[1] if inv.op == "<=" and inv.args[0].op == "global"
             and inv.args[0].kind == "Nat" and inv.args[0].value.startswith("@")
             and inv.args[1].op == "global" and inv.args[1].value == "capacity"}
    if len(sites) != 1:
        return None
    (header, slot), = sites
    used, descending = None, []
    for event in execution["trace"]:
        pc = event["block"]
        b = blocks[pc]
        if b.op == "state" and b.args[0] == slot:
            if b.args[1].op != "literal" or used is not None:
                return None
            used = b.args[1].value
        if pc == header:
            rank = data["n"] - len(descending)
            if event["rank"] != rank or event["taken"] != (rank > 0) or used is None:
                return None
            descending.append(used)
        for dest, _, value in event.get("assignments", ()):
            if dest == slot:
                used = value
    if len(descending) == data["n"]+1:
        return descending[::-1]
    return None


def _render(instance, table, chosen, used=None, writes=None):
    data = dict(instance.parameters)
    n, cap = data["n"], data["capacity"]
    if writes is None:
        writes = enumerate(table[cap+1:], cap+1)
    events = ", ".join(f"({pos}, {value})" for pos,value in writes)
    if used is None:
        used = [0]*(n+1)
        for i in reversed(range(n)):
            used[i] = used[i+1] + data["w"][i]*chosen[i]
    source = f"""import ORProof.KnapsackLoop
import ORProof.Audit
open ORProof.Indexed ORProof.Knapsack
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def weights : Vec := fun j => ({list(data["w"])} : List Nat)[j]?.getD 0
def profits : Values := fun j => ({list(data["v"])} : List Int)[j]?.getD 0
def table : Table := fun i c => ({table} : List Int)[i * {cap + 1} + c]?.getD 0
def chosen : Vec := fun j => ({chosen} : List Nat)[j]?.getD 0
def usage : Vec := fun j => ({used} : List Nat)[j]?.getD 0
def events : List (Nat × Int) := [{events}]

theorem rowsOK : Rows weights profits {n} {cap} table := by
  constructor
  · have h : ∀ c : Fin {cap + 1}, table 0 c.val = 0 := by decide
    exact fun c hc => h ⟨c, Nat.lt_succ_of_le hc⟩
  · have h : ∀ i : Fin {n}, ∀ c : Fin {cap + 1}, table (i.val + 1) c.val =
        if weights i.val ≤ c.val then max (table i.val c.val)
          (table i.val (c.val - weights i.val) + profits i.val) else table i.val c.val := by decide
    exact fun i c hi hc => h ⟨i, hi⟩ ⟨c, Nat.lt_succ_of_le hc⟩

theorem recoveryOK : ∀ j, j < {n} → chosen j = recover weights table {n} {cap} j := by
  have h : ∀ j : Fin {n}, chosen j.val = recover weights table {n} {cap} j.val := by decide
  exact fun j hj => h ⟨j, hj⟩

theorem backtrackOK : Backtrack weights {n} {cap} table chosen usage := by
  constructor
  · decide
  · have h : ∀ i : Fin {n},
        let room := {cap} - usage (i.val + 1)
        chosen i.val = (if table i.val room < table (i.val+1) room then 1 else 0) ∧
        usage i.val = usage (i.val+1) + weights i.val * chosen i.val := by decide
    exact fun i hi => h ⟨i, hi⟩

theorem solutionOK :
    usage 0 = weight weights {n} chosen ∧ feasible weights {n} {cap} chosen ∧
    value profits {n} chosen = table {n} {cap} ∧
    ∀ x, feasible weights {n} {cap} x → value profits {n} x ≤ value profits {n} chosen :=
  backtrackOptimal rowsOK backtrackOK

theorem loopAgreement :
    let s := runTable weights profits {n} {cap}
    (∀ i c, i ≤ {n} → c ≤ {cap} → table i c = flat weights profits {n} {cap} i c) ∧
    (∀ k, k ≤ {n} → usage k = s.history k) ∧
    (∀ k, k < {n} → chosen k = s.chosen k) :=
  matchesRun rowsOK backtrackOK

theorem writesOK : ORProof.TableLoop.WriteTrace {cap+1} {n} (entry weights profits) 0 events := by
  apply ORProof.TableLoop.checkedWrites (entryLocal _ _ _) (flatSpec.mp rowsOK) (by decide)
  have h : ∀ i : Fin {n}, ∀ c : Fin {cap+1}, events[i.val * {cap+1} + c.val]? =
      some (i.val * {cap+1} + c.val + {cap+1}, table (i.val+1) c.val) := by decide
  exact fun i c hi hc => h ⟨i, hi⟩ ⟨c, hc⟩

run_cmd ORProof.audit `rowsOK
run_cmd ORProof.audit `recoveryOK
run_cmd ORProof.audit `backtrackOK
run_cmd ORProof.audit `solutionOK
run_cmd ORProof.audit `loopAgreement
run_cmd ORProof.audit `writesOK
"""
    return source + "".join(f"run_cmd ORProof.audit `{name}\n" for name in THEOREMS)


def verify_table(instance, table, chosen, *, used=None, writes=None):
    """Check the complete finite table against the independently specified recurrence."""
    data = _model(instance)
    size = (data["n"]+1) * (data["capacity"]+1)
    if type(table) is not list or len(table) != size or any(type(v) is not int for v in table):
        raise Diagnostic("E_TABLE", "/table", size, "expected integer cells")
    eva = instance.evaluate(dict(x=chosen))
    mismatch = first_error(data, table)
    if mismatch:
        return dict(status="refuted", reason="recurrence", cell=mismatch)
    if not eva.feasible or eva.objective != table[-1]:
        return dict(status="refuted", reason="point_mismatch", feasible=eva.feasible,
                    objective=eva.objective, cell=table[-1])
    if used is not None and (type(used) is not list or len(used) != data["n"]+1 or
                             any(type(u) is not int or u < 0 for u in used)):
        raise Diagnostic("E_TABLE", "/usage", "n+1 natural accumulators", "invalid")
    if writes is not None and (type(writes) is not list or len(writes) != data["n"]*(data["capacity"]+1)
                               or any(type(e) is not list or len(e) != 2 or type(e[0]) is not int or e[0] < 0
                                      or type(e[1]) is not int for e in writes)):
        raise Diagnostic("E_TABLE", "/writes", "one [natural address, integer value] per update", "invalid")
    source = _render(instance, table, list(chosen), used, writes)
    result = dict(target_source=source, target_sha256=digest(source), instance=instance.id,
                  supplied_usage=used is not None,
                  objective=eva.objective, point=dict(x=list(chosen)), rows=data["n"]+1, cells=len(table))
    try:
        version = build(ROOT)
        built = lake(ROOT, "build", "ORProof.KnapsackLoop")
        if built.returncode:
            raise RuntimeError(built.stdout)
        status, axioms, log = audited_module(ROOT, source, NAMES, backend=check_module)
    except (OSError, RuntimeError, subprocess.TimeoutExpired) as exc:
        return dict(result, status="unknown", reason="backend_unavailable", detail=str(exc))
    if status == "accepted":
        result["loop_model"] = dict(
            scope="lean_definition", definition="ORProof.Knapsack.runTable",
            optimality="ORProof.Knapsack.runOptimal", agreement="loopAgreement",
            cells=size, choices=data["n"], accumulators=data["n"]+1,
            updates=data["n"]*(data["capacity"]+1), order="writesOK",
            writes_source="supplied" if writes is not None else "derived",
            usage_source="supplied" if used is not None else "derived",
            program_refinement="open")
    return dict(result, status="kernel_table_checked" if status == "accepted" else status,
                toolchain=version, axioms=axioms, log="" if status == "accepted" else log)


def compare(dp, search, task, instance, saved=UNSAVED, *, fuel=100000, source_text=None):
    """Check a certificate from scratch, and bind all claims if replaying a full report."""
    full = type(saved) is dict and saved.get("schema") == REPORT
    certificate = saved.get("certificate") if full else saved
    result = _compare(dp, search, task, instance, certificate, fuel=fuel, source_text=source_text)
    if full and identity(REPORT, saved) != identity(REPORT, result):
        raise Diagnostic("E_EVIDENCE", "/report", identity(REPORT, result), identity(REPORT, saved))
    return result


def _compare(dp, search, task, instance, saved, *, fuel, source_text):
    data = _model(instance)
    contract = task.contract
    contract.require_instance(instance)
    require(contract.stop == "decision" and [g.kind for g in contract.guarantees] == ["optimal"]
            and task.trust == "exact_finite", "/contract", "finite optimal decision", contract.id)
    files = table_program.SOURCES + ("ORProof/KnapsackLoop.lean", "ORProof/TableLoop.lean", "ORProof/Knapsack.lean",
             "ORProof/Indexed.lean", "ORProof/Loop.lean", "ORProof/Audit.lean", "lean-toolchain",
             "../library/knapsack.py", "../core/contracts/check.py", "../core/search/boxes.py",
             "../core/search/intervals.py", "kernel.py")
    scope = dict(instance=instance.id, problem=instance.problem.id, contract=contract.id, task=task.id,
                 table=dp.bind(task).id, search=search.bind(task).id, fuel=fuel,
                 sources={f: digest((ROOT / f).read_text(encoding="utf8")) for f in files})
    if source_text is not None:
        scope["table_source"] = digest(source_text)
        if lower(instance.problem, parse(source_text)[0]).id != dp.id:
            raise Diagnostic("E_SCOPE", "/table_source", dp.id, "different lowered program")
    if saved is not UNSAVED:
        fields(saved, "/certificate", ("schema", "scope", "table", "search"))
        if saved["schema"] != SCHEMA or identity(SCHEMA, saved["scope"]) != identity(SCHEMA, scope):
            raise Diagnostic("E_SCOPE", "/certificate/scope", scope, saved["scope"])

    def execution(program, name):
        if saved is UNSAVED:
            return run(program, task, instance, limit=1, fuel=fuel)
        return replay(program, task, instance, saved[name], limit=1, fuel=fuel)

    dynamic = execution(dp, "table")
    branch = execution(search, "search")
    certificate = dict(schema=SCHEMA, scope=scope, table=dynamic, search=branch)
    search_exit = branch.get("exit", {})
    valid_search = (branch["status"] == "execution_checked" and search_exit.get("coverage") == "box_cover"
                    and search_exit.get("conclusion") == "optimal")
    result = dict(schema=REPORT, certificate=certificate, search_exit=search_exit,
                  status="incomplete", trust=dict(table="lean_kernel", search="python_exact",
                  translation="trusted", implementation_refinement="open", program_family="open"))
    raw = dynamic.get("exit", {})
    if (dynamic["status"] != "execution_checked"
            and not (dynamic["status"] == "unknown" and raw.get("reason") == "enumeration_limit")):
        result["table_proof"] = dict(status="open", execution=dynamic["status"],
                                     diagnostic=dynamic.get("diagnostic"))
        if dynamic.get("diagnostic", {}).get("code") == "E_ASSERT":
            try:
                result["table_proof"]["cell"] = first_error(data, _table(dp, dynamic, data))
            except Diagnostic as exc:
                result["table_proof"]["extraction"] = exc.record()
        return result
    writes = []
    values = _table(dp, dynamic, data, writes)
    used = _usage(dp, dynamic, data)
    proof = verify_table(instance, values, dynamic["output"]["point"]["x"], used=used, writes=writes)
    result["backtrack"] = dict(source="execution" if used is not None else "point", usage=used,
                               status="trace_checked" if used is not None and proof["status"] ==
                               "kernel_table_checked" else "open")
    result["table_proof"] = proof
    result["cost"] = dict(input=dynamic["cost"]["input"], updates=len(values)-data["capacity"]-1,
                          capacity=data["capacity"], table_cells=len(values),
                          search_transitions=search_exit.get("transitions"))
    if proof["status"] == "kernel_table_checked":
        result["structured_program"] = table_program.check_translation(dp, source_text=source_text)
        result["table_exit"] = dict(contract=contract.id, instance=instance.id, status="exit_checked",
                                    conclusion="optimal", point=proof["point"], objective=proof["objective"],
                                    coverage="table_recurrence", proof=proof["target_sha256"])
    if "table_exit" in result and valid_search:
        if proof["objective"] != search_exit["objective"]:
            raise Diagnostic("E_CONFLICT", "/objective", proof["objective"], search_exit["objective"])
        result.update(status="optima_checked", objective=proof["objective"],
                      same_point=proof["point"] == search_exit["point"])
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--problem", default="examples/knapsack.json")
    parser.add_argument("--contract", default="examples/contracts/decision.json")
    parser.add_argument("--analysis", default="examples/program/pack_analysis.json")
    parser.add_argument("--data", default="examples/items.json")
    parser.add_argument("--table", default="examples/program/knapsack_dp.orp")
    parser.add_argument("--search", default="examples/program/boxes.orp")
    parser.add_argument("--fuel", type=int, default=100000)
    parser.add_argument("--replay")
    parser.add_argument("--require-source-proof", action="store_true",
                        help="include the table source in a kernel-checked theorem and require it to pass")
    parser.add_argument("--export-source-proof", type=Path, metavar="NEW.lean",
                        help="require a source proof and export it for comparison with submitted.orp")
    args = parser.parse_args()
    args.require_source_proof = args.require_source_proof or args.export_source_proof is not None
    try:
        task, (instance,) = inputs(args.problem, args.contract, args.analysis, [args.data])

        def program(text):
            return lower(instance.problem, parse(text)[0])

        table = Path(args.table).read_bytes().decode("utf8").replace("\r\n", "\n")
        search = Path(args.search).read_text(encoding="utf8")
        saved = load(args.replay) if args.replay else UNSAVED
        result = compare(program(table), program(search), task, instance, saved, fuel=args.fuel,
                         source_text=table if args.require_source_proof else None)
        if args.export_source_proof is not None:
            table_program.export_source_proof(args.export_source_proof, result)
    except Diagnostic as exc:
        result = dict(status="invalid", diagnostic=exc.record())
    except (OSError, UnicodeError, RecursionError) as exc:
        result = dict(status="invalid", diagnostic=dict(code="E_INPUT", reason=str(exc)))
    print(json.dumps(result, ensure_ascii=True, indent=2))
    source = result.get("structured_program", {}).get("source_check", {})
    return int(result["status"] != "optima_checked" or
               (args.require_source_proof and source.get("status") != "proved"))


if __name__ == "__main__":
    sys.exit(main())
