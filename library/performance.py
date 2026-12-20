"""Trace coverage and transfer for the two-stage list scheduling program."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

from core.analysis import class_lower, replay_class_lower
from core.math import Diagnostic, canonical, fields, identity, load
from core.program import lower
from formal.analysis import verify_floor
from formal.indexed import expr, require
from formal.kernel import ROOT, audited_module, check_module, digest
from formal.loops import check_generated, validate_graph
from frontends.analysis import inputs
from frontends.program_text import parse
from . import move_first
from .ratio_bridge import bridge

RULE = "orproof.move-first-analysis.v1"
BRANCHES = ("empty", "zero", "first", "small", "largeLeft", "largeRight")
UNSAVED = object()
SCHEMA = "orproof.performance-certificate.v1"
REPORT = "orproof.performance-report.v1"


def _paths(blocks, numerator=2, denominator=3):
    # Preserve both orientations of the last case, since the load coordinates are named.
    return [dict(branch=tag, guard=guard, origins=[blocks[i].path for i in indices], theorem=tag+"Bound")
            for tag, guard, indices in (
                ("empty", "n = 0", ("empty", "early")),
                ("zero", "0 < n and B = 0", ("bound", "answer")),
                ("first", "B > 0 and i = 0", ("load", "front", "promote", "choice", "place")),
                ("small", f"B > 0 and i > 0 and {denominator}*q <= {numerator}*B", ("compare", "least", "choice", "place")),
                ("largeLeft", f"B > 0 and i > 0 and {denominator}*q > {numerator}*B and "
                 f"{denominator}*a > {numerator}*B", ("compare", "hit", "promote", "choice", "place")),
                ("largeRight", f"B > 0 and i > 0 and {denominator}*q > {numerator}*B and "
                 f"{denominator}*b > {numerator}*B", ("compare", "hit", "promote", "choice", "place")),
            )]


def _definitions(blocks, ratio, paths):
    early = expr(blocks["empty"].args[0], {"n": "n", "p": "p"})
    answer = expr(blocks["early"].args[0][1], {blocks.slot("plan"): "(startState n p).plan"})
    branches = ", ".join("." + row["branch"] for row in paths)
    return f"""open ORProof.Analysis ORProof.Performance
def actual (n : Nat) (p : Vec) (r : Run) : Prop :=
  if {early} then r.scans = [] ∧ r.first = 0 ∧ r.actions = [] ∧ r.plan = {answer}
  else Trace (search n p) (startScan n p) r.scans r.first ∧
       Trace (schedule n p r.first) (startState n p) r.actions r.plan

def branches : List Branch := [{branches}]
def abstractSet (x : Point) := x.branch ∈ branches ∧ region x
def violation (n : Nat) (p : Vec) (r : Run) : Int :=
  {ratio.denominator} * (objective n p r.plan : Int) - {ratio.numerator} * (lowerBound n p : Int)
def abstractGap (x : Point) : Int := {ratio.denominator} * (x.z : Int) - {ratio.numerator} * (x.B : Int)

abbrev Outputs := Nat → Vec → Vec → Prop
def allOutputs (n : Nat) (p m : Vec) := ∃ r, actual n p r ∧ r.plan = m
def totalSolutions (A : Outputs) :=
  ∀ n p, (∃ m, A n p m) ∧ ∀ m, A n p m → binary n m
def satisfiesRatio (A : Outputs) (num den : Int) :=
  ∀ n p m, A n p m → den * (objective n p m : Int) ≤ num * (lowerBound n p : Int)
"""


def analysis_model(program, task, *, certificate=None):
    from .schedule_model import derive, threshold
    blocks, _, _ = move_first._shape(program, task)
    t = threshold(blocks)
    model = derive(program, task, blocks, _paths(blocks, t.numerator, t.denominator))
    if certificate is not None:
        fields(certificate, "/certificate", ("schema", "model", "bounds", "refinements"))
        rows = certificate["refinements"]
        if type(rows) is not list or len(rows) > 64:
            raise Diagnostic("E_BUDGET", "/refinements", "at most 64 rows", "invalid")
        for row in rows:
            model = model.extend(row)
    return model


def generate(program, task, *, linear=None):
    require(task.trust == "lean" and task.algorithm_class.membership == "total",
            "/analysis", "Lean, total offline solution class", task.id)
    baseline, source = move_first.generate(program, task)
    blocks, _, _ = move_first._shape(program, task)
    ratio = task.guarantee.amount
    paths = _paths(blocks)
    if linear is not None:
        from formal.linear import branch_proof
        model = analysis_model(program, task, certificate=linear)
        checked = model.check(linear)
        paths = model.subject["paths"]
    source = "import ORProof.Performance\n" + source[:source.index("run_cmd")]
    source += _definitions(blocks, ratio, paths)
    nodes = [dict(row, line=row["line"]+1) for row in baseline["nodes"]]

    def theorem(name, statement, proof, path, deps):
        nonlocal source
        nodes.append(dict(name=name, formula=statement, path=path, line=source.count("\n")+1,
                          dependencies=list(deps)))
        source += f"theorem {name} : {statement} := by\n  {proof}\n"

    theorem("executionOK", "actual = execution", """funext n p r
  unfold actual execution
  rw [scanOK, machineOK, (initOK n p).1, (initOK n p).2]""",
            "/body", ["scanOK", "machineOK", "initOK"])
    theorem("existsRun", "∀ n p, ∃ r, actual n p r", """intro n p
  have h := (checkedLoop n p).2.2
  unfold runFamily at h
  by_cases hz : n = 0
  · exact ⟨⟨[], 0, [], (startState n p).plan⟩, by simp [actual, hz]⟩
  · rw [if_neg hz] at h
    obtain ⟨xs, f, hs⟩ := realizes h
    have next := exitPost h hs
    obtain ⟨ys, m, hp⟩ := realizes next
    exact ⟨⟨xs, f, ys, m⟩, by rw [actual, if_neg hz]; exact ⟨hs, hp⟩⟩""",
            "/body", ["checkedLoop"])
    theorem("pathCoverage", "∀ tag : Branch, tag ∈ branches", "intro tag; cases tag <;> decide",
            "/abstraction/branches", [])
    theorem("coverageOK", "∀ n p, Covers (actual n p) abstractSet (relation n p)", """intro n p r tr
  rw [executionOK] at tr
  obtain ⟨x, hx, link⟩ := (coverage n p r tr).2
  exact ⟨x, ⟨pathCoverage _, hx⟩, link⟩""",
            "/abstraction/coverage", ["executionOK", "pathCoverage", "permutationOK", "firstOK", "workOK"])
    theorem("dominationOK", "∀ n p, Dominates (actual n p) abstractSet (relation n p) "
            "(violation n p) abstractGap", """intro n p r x tr hx link
  rw [executionOK] at tr
  exact domination n p r x tr hx.2 link""",
            "/abstraction/domination", ["executionOK", "postOK"])
    theorem("zeroOK", "∀ n p r, actual n p r → lowerBound n p = 0 → objective n p r.plan = 0",
            """intro n p r tr hz
  rw [executionOK] at tr
  exact zeroCost (coverage n p r tr).1 hz""", blocks["early"].path, ["executionOK", "postOK"])
    for i, path in enumerate(paths):
        proof = """intro x branch hx
  simp only [region, branch, common] at hx
  unfold abstractGap
  omega"""
        deps = []
        if linear is not None:
            branch = model.branches[i]
            proof = branch_proof(branch, checked[path["branch"]])
            origins = {row.origin.get("lemma") for row in branch.rows}
            deps = [n["name"] for n in nodes if n["name"] in origins]
        theorem(path["theorem"], f"∀ x : Point, x.branch = .{path['branch']} → region x → abstractGap x ≤ 0",
                proof, f"/abstraction/branches/{i}", deps)
    cases = "\n".join(f"  | {row['branch']} => exact {row['theorem']} x h hx.2" for row in paths)
    theorem("abstractUpper", "∀ x, abstractSet x → abstractGap x ≤ 0",
            "intro x hx\n  cases h : x.branch with\n" + cases, "/abstraction/upper",
            [row["theorem"] for row in paths])
    theorem("transferOK", "∀ n p r, actual n p r → violation n p r ≤ 0",
            "intro n p; exact transfer (coverageOK n p) (dominationOK n p) abstractUpper",
            blocks["answer"].path, ["coverageOK", "dominationOK", "abstractUpper"])
    theorem("memberOK", "totalSolutions allOutputs", """intro n p
  obtain ⟨r, tr⟩ := existsRun n p
  refine ⟨⟨r.plan, r, tr, rfl⟩, ?_⟩
  rintro m ⟨t, ht, rfl⟩
  rw [executionOK] at ht
  exact (coverage n p t ht).1""", "/analysis/algorithm_class", ["existsRun", "executionOK"])
    theorem("checkedPerformance", "totalSolutions allOutputs ∧ "
            f"satisfiesRatio allOutputs {ratio.numerator} {ratio.denominator} ∧ "
            "(∀ n p m, binary n m → lowerBound n p ≤ objective n p m) ∧ "
            "(∀ n p r, actual n p r → lowerBound n p = 0 → objective n p r.plan = 0)",
            """refine ⟨memberOK, ?_, referenceOK, zeroOK⟩
  rintro n p m ⟨r, h, rfl⟩
  have bound := transferOK n p r h
  unfold violation at bound
  omega""",
            "/analysis", ["memberOK", "transferOK", "referenceOK", "zeroOK"])
    source += "".join(f"run_cmd ORProof.audit `{node['name']}\n" for node in nodes)
    files = ("ORProof/Performance.lean", "ORProof/Analysis.lean", "../library/performance.py",
             "../core/math/data.py", "../core/contracts/check.py")
    extra = {f: digest((ROOT / f).read_text(encoding="utf8")) for f in files}
    scope = dict(baseline["scope"], rule=RULE, selector=program.bind(task).selector,
                 algorithm_class=task.algorithm_class.id, parent_graph=identity("loop-graph", baseline),
                 paths=paths, target_sha256=digest(source), sources={**baseline["scope"]["sources"], **extra})
    if linear is not None:
        scope.update(analysis_model=model.id, linear_bounds=identity("linear-bounds", linear))
        scope["sources"].update(model.subject["sources"])
    for node in nodes:
        node["id"] = identity("loop-goal.v1", [scope, node["name"], node["formula"], node["dependencies"]])
    return dict(schema="orproof.loop-graph.v1", scope=scope, root="checkedPerformance", nodes=nodes), source


def _validate(saved, graph):
    fields(saved, "/certificate", ("schema", "upper", "lower", "composition"))
    if saved["schema"] != SCHEMA:
        raise Diagnostic("E_SCHEMA", "/certificate/schema", SCHEMA, saved["schema"])
    upper = saved["upper"]
    if type(upper) is not dict or type(upper.get("scope")) is not dict:
        raise Diagnostic("E_TYPE", "/certificate/upper", "analysis goal graph", "invalid")
    scope = upper["scope"]
    for key in ("actions", "selector", "algorithm_class", "reference", "computation", "program", "subject"):
        if key not in scope or scope[key] != graph["scope"][key]:
            raise Diagnostic("E_SCOPE", "/certificate/upper/scope/" + key, graph["scope"][key], scope.get(key))
    if scope.get("paths") != graph["scope"]["paths"]:
        raise Diagnostic("E_COVERAGE", "/certificate/upper/scope/paths", BRANCHES, "changed path or origin")
    validate_graph(upper, graph)


def _composition(task, instance, graph, certificate):
    files = ("analysis.py", "../library/ratio_bridge.py", "../core/analysis/evidence.py",
             "../core/problem/domain.py")
    return dict(task=task.id, instance=instance.id, algorithm_class=task.algorithm_class.id,
                reference=task.reference_id, actions=task.contract.actions, selector=graph["scope"]["selector"],
                upper=identity("loop-graph", graph), lower=identity("class-floor", certificate),
                sources={path: digest((ROOT / path).read_text(encoding="utf8")) for path in files})


def _lower(task, instance, row, limit):
    if "certificate" not in row:
        return row
    try:
        return verify_floor(task, instance, row["certificate"], limit=limit)
    except (OSError, RuntimeError, subprocess.TimeoutExpired) as exc:
        return dict(row, status="unknown", reason="backend_unavailable", detail=str(exc))
    except Diagnostic as exc:
        if exc.code not in ("E_ENCODING", "E_BUDGET"):
            raise
        return dict(row, status="unknown", diagnostic=exc.record())


def _link(task, instance, proof, floor, composition):
    if proof["program_theorem"] != "proved" or floor["status"] != "kernel_lower_checked":
        return dict(status="open", reason="missing_bound")
    if floor["kernel"]["toolchain"] != proof["toolchain"]:
        return dict(status="open", reason="toolchain_changed")
    # Recheck both statements in one environment, including the input/output maps.
    suffix, names = bridge(task, instance, floor["certificate"])
    module = proof["target_source"] + suffix
    evidence = dict(binding=identity("composition", composition), appendix=suffix, target_sha256=digest(module),
                    declarations=names, toolchain=proof["toolchain"])
    try:
        expected = [node["name"] for node in proof["graph"]["nodes"]] + names
        status, axioms, log = audited_module(ROOT, module, expected, backend=check_module)
    except (OSError, RuntimeError, subprocess.TimeoutExpired) as exc:
        return dict(evidence, status="unknown", reason="backend_unavailable", detail=str(exc))
    return dict(evidence, status="proved" if status == "accepted" else status, axioms=axioms,
                log="" if status == "accepted" else log)


def verify(program, task, instance, saved=UNSAVED, *, limit=100000, linear=None):
    graph, source = generate(program, task, linear=linear)
    task.contract.require_instance(instance)
    checked = task.contract.problem.bind({k: canonical(v) for k, v in instance.parameters})
    if checked.id != instance.id:
        raise Diagnostic("E_SUBJECT", "/input", checked.id, instance.id)
    if saved is not UNSAVED:
        _validate(saved, graph)
    if saved is not UNSAVED and saved["lower"] is not None:
        row = replay_class_lower(task, checked, saved["lower"], limit=limit)
    else:
        row = class_lower(task, checked, limit=limit)
    lower_cert = row.get("certificate")
    composition = _composition(task, checked, graph, lower_cert)
    if saved is not UNSAVED:
        if row["status"] == "unknown":
            # A smaller replay budget can leave a previously checkable floor unfinished.
            expected = _composition(task, checked, graph, saved["lower"])
        else:
            expected = composition
            if saved["lower"] is None and lower_cert is not None:
                raise Diagnostic("E_COVERAGE", "/certificate/lower", "all feasible assignments", None)
        if identity("composition", expected) != identity("composition", saved["composition"]):
            raise Diagnostic("E_EVIDENCE", "/certificate/composition", "current theorem pair", "mismatch")
    certificate = dict(schema=SCHEMA, upper=graph, lower=lower_cert, composition=composition)
    proof = check_generated(graph, source, "ORProof.Performance")
    floor = _lower(task, checked, row, limit)
    joined = _link(task, checked, proof, floor, composition)
    upper_ok = proof["program_theorem"] == "proved"
    lower_ok = floor["status"] == "kernel_lower_checked"
    linked = joined["status"] == "proved"
    tight = linked and "tightRatio" in joined["declarations"]
    status = "kernel_tight_checked" if tight else "kernel_bounds_checked" if linked else "incomplete"
    if upper_ok:
        proof["trust"]["membership"] = "total_solution_relation"
        proof["receipt"]["translations"]["membership"] = "proved"
    return dict(schema=REPORT, status=status, analysis=task.describe(), certificate=certificate,
                program_upper=canonical(task.guarantee.amount) if upper_ok else None,
                class_lower=floor["lower"] if lower_ok else None,
                coverage="proved" if upper_ok else "open", domination="proved" if upper_ok else "open",
                zero_reference="proved" if upper_ok else "open",
                membership="proved" if upper_ok else "open",
                worst_case=dict(instance=checked.id, actions="all", status="attained") if tight else dict(status="open"),
                tightness="proved" if tight else "open", upper_proof=proof, lower_proof=floor,
                combination=joined, limit=limit)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--problem", default="examples/two_machines.json")
    parser.add_argument("--contract", default="examples/analysis/b01.json")
    parser.add_argument("--analysis", default="examples/analysis/offline.json")
    parser.add_argument("--program", default="examples/program/move_first.orp")
    parser.add_argument("--data", default="examples/analysis/three_equal.json")
    parser.add_argument("--limit", type=int, default=100000)
    parser.add_argument("--replay")
    args = parser.parse_args()
    try:
        task, instances = inputs(args.problem, args.contract, args.analysis, [args.data])
        raw, _ = parse(Path(args.program).read_text(encoding="utf8"))
        program = lower(task.contract.problem, raw)
        saved = load(args.replay) if args.replay else UNSAVED
        if type(saved) is dict and saved.get("schema") == REPORT:
            saved = saved.get("certificate")
        result = verify(program, task, instances[0], saved, limit=args.limit)
    except Diagnostic as exc:
        result = dict(status="blocked" if exc.code == "E_ENCODING" else "invalid", diagnostic=exc.record())
    except (OSError, UnicodeError) as exc:
        result = dict(status="invalid", diagnostic=dict(code="E_FILE", reason=str(exc)))
    except RecursionError:
        result = dict(status="invalid", diagnostic=dict(code="E_DEPTH", reason="nesting limit"))
    print(json.dumps(result, ensure_ascii=True, indent=2))
    return int(result["status"] not in ("kernel_tight_checked", "kernel_bounds_checked"))


if __name__ == "__main__":
    sys.exit(main())
