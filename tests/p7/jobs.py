"""External JSP transfer under the frozen P7 engine. No scheduling inside the checker."""
from hashlib import sha1
import json
import platform
import sys
from time import perf_counter

from checks.freeze import _stamp, inventory
from core.math import identity, load
from core.program import lower, replay, run
from formal import kernel
from tests.p7 import relocation
from tests.p7.transfer import MODES, b03, window_control
from frontends.analysis import inputs
from frontends.program_text import parse
from tests.p7.unweighted import ROOT, PIN, verify

J = ROOT/"examples/p7/jobs"
MANIFEST = load(J/"manifest.json")
TASK, _ = inputs(J/"model.json", J/"contract.json", J/"offline.json", [])
MODEL = TASK.contract.problem
PROGRAMS = {k: lower(MODEL, parse((J/(k+".orp")).read_text(encoding="utf8"))[0])
            for k in MANIFEST["algorithms"]}


def read_fixture(row):
    text = load(J/(row["id"]+".json"))["text"]
    data = text.encode("utf8")
    if sha1(f"blob {len(data)}\0".encode()+data).hexdigest() != row["blob"]:
        raise ValueError("changed benchmark data")
    lines = text.strip().splitlines()
    n, m = map(int, lines[0].split())
    if len(lines) != n+1 or min(n,m) < 1:
        raise ValueError("invalid dimensions")
    duration, device, slot = [], [], [None]*(n*m)
    for j, line in enumerate(lines[1:]):
        raw = list(map(int, line.split()))
        if len(raw) != 2*m or sorted(raw[::2]) != list(range(m)) or min(raw[1::2]) < 1:
            raise ValueError("each job must visit every machine once")
        for machine, length in zip(raw[::2], raw[1::2]):
            slot[machine*n+j] = len(duration)
            duration.append(length)
            device.append(machine)
    return dict(jobs=n, machines=m, count=n*m, links=m-1, duration=duration, device=device, slot=slot)


def independent(data, x):
    """Rebuild intervals in job order, independent of the model's machine inverse."""
    jobs, machines = data["jobs"], data["machines"]
    if len(x) != jobs*machines or any(type(t) is not int or t < 0 for t in x):
        raise ValueError("start domain")
    queues = [[] for _ in range(machines)]
    loads = []
    for j in range(jobs):
        end, total = 0, 0
        for k in range(machines):
            i = j*machines+k
            if x[i] < end:
                raise ValueError("precedence violation")
            duration = data["duration"][i]
            total += duration
            end = x[i]+duration
            queues[data["device"][i]].append((x[i], end))
        loads.append(total)
    for queue in queues:
        queue.sort()
        if any(next_[0] < prev[1] for prev, next_ in zip(queue, queue[1:])):
            raise ValueError("machine overlap")
    work = [sum(b-a for a,b in queue) for queue in queues]
    return max(q[-1][1] for q in queues), max(loads), max(work)


def execute(data, program, *, fuel=None):
    start = perf_counter()
    if fuel is None:
        fuel = MANIFEST["fuel"]
    instance = MODEL.bind(data)
    bound = TASK.guarantee.bound.evaluate(dict(instance.parameters))
    trace = run(program, TASK, instance, fuel=fuel, limit=1)
    elapsed = perf_counter()-start
    if replay(program, TASK, instance, trace, fuel=fuel, limit=1) != trace:
        raise AssertionError("trace mismatch")
    if "output" not in trace:
        return dict(status="incomplete", diagnostic=trace.get("diagnostic"), seconds=elapsed,
                    fuel=fuel, total_seconds=perf_counter()-start, program=program.id, instance=instance.id,
                    counts=trace["counts"], trace=identity("execution", trace), replayed=True)
    output = trace["output"]["point"]
    end, job, machine = independent(data, output["x"])
    if (trace["exit"].get("conclusion") != "feasible" or trace["exit"]["objective"] != end
            or bound != max(job, machine) or trace["exit"].get("reason") != "enumeration_limit"):
        raise AssertionError(trace["exit"])
    return dict(status="within_bound" if end <= TASK.guarantee.amount*bound else "miss",
                makespan=end, lower=bound, job=job, machine=machine, point=output, seconds=elapsed,
                fuel=fuel, replayed=True, total_seconds=perf_counter()-start, counts=trace["counts"],
                instance=instance.id, program=program.id, trace=identity("execution",trace),
                actions=trace["actions"], interpreter_exit=trace["exit"], family="open")


def check_window(data, window):
    # Establish hypotheses independently of window search and of the candidate schedule.
    selected = window["indices"]
    if not selected or len(set(selected)) != len(selected):
        raise ValueError("empty or repeated operation")
    lengths = []
    p = data["duration"]
    m = data["machines"]
    for i in selected:
        if not 0 <= i < len(p) or data["device"][i] != window["machine"]:
            raise ValueError("wrong resource")
        j = i//m
        if sum(p[j*m:i]) < window["release"] or sum(p[i+1:(j+1)*m]) < window["tail"]:
            raise ValueError("unsupported window")
        lengths.append(p[i])
    if window["load"] != sum(lengths) or window["lower"] != sum(lengths)+window["release"]+window["tail"]:
        raise ValueError("wrong load or conclusion")
    return lengths


def window_proof(cases):
    """Certify the arithmetic and capacity theorem. Mapping into intervals stays trusted."""
    path = ROOT/"library/p7/Window.lean"
    source = path.read_text(encoding="utf8")+"\nopen ORProof.Indexed\nset_option maxRecDepth 8192\n"
    names = ["Window.capacity"]
    for idx, (data, w) in enumerate(cases):
        lengths = check_window(data, w)
        n, a, b, target = len(lengths), w["release"], w["tail"], w["lower"]
        name = f"windowBound{idx}"
        names.append(name)
        source += f"""
def len{idx} (i : Nat) : Nat := ({lengths} : List Nat)[i]?.getD 0
theorem {name} (T : Nat) (s : Vec)
    (inside : ∀ i, i < {n} → {a} ≤ s i ∧ s i + len{idx} i + {b} ≤ T)
    (sep : ∀ i j, i < {n} → j < {n} → i ≠ j →
      s i + len{idx} i ≤ s j ∨ s j + len{idx} j ≤ s i) : {target} ≤ T := by
  have bound := Window.capacity {n} {a} {b} T s len{idx} (by decide) inside sep
  have exactLoad : {a} + sumN {n} len{idx} + {b} = {target} := by decide
  rw [exactLoad] at bound
  exact bound
run_cmd ORProof.audit `{name}
"""
    kernel.build(kernel.ROOT)
    build = kernel.lake(kernel.ROOT, "build", "ORProof.Indexed")
    if build.returncode:
        raise RuntimeError(build.stdout)
    status, axioms, log = kernel.check_module(kernel.ROOT, source, names)
    if status != "accepted":
        raise AssertionError(log)
    return dict(status=status, source=source, digest=kernel.digest(source), axioms=axioms,
                scope="conditional_resource_bounds", interval_mapping="trusted", program_family="open")


def check_predecessor(frozen):
    if identity("manifest", MANIFEST) != "6b85a671f4d1aa2518e9d9da8d3404f2f7a3798552aa20b0073a46fbef51e64a":
        raise ValueError("changed protocol")
    files, _ = inventory(ROOT)
    old = {k:v for k,v in files.items() if k not in frozen["additions"]
           or k in MANIFEST["preexisting_extensions"]}
    old = relocation.predecessor(old)
    if len(old) != 401 or _stamp(old) != MANIFEST["prior_source"]:
        raise ValueError("changed pre-selection sources")


def study():
    started = perf_counter()
    frozen = verify(expect=PIN)
    if frozen["status"] != "unchanged":
        raise ValueError("source drift")
    check_predecessor(frozen)
    declared = MANIFEST["instances"]
    if (tuple(r["id"] for r in declared) != ("ta01","ta41","ta71","dmu41","dmu61","dmu76")
            or MANIFEST["ratio"] != TASK.guarantee.amount or MANIFEST["fuel"] != 2000000
            or tuple(PROGRAMS) != ("cyclic", "earliest")):
        raise ValueError("changed selection or baseline")
    records, cases = [], []
    for row in declared:
        data = read_fixture(row)
        instance = MODEL.bind(data)
        results = {k: execute(data, program) for k,program in PROGRAMS.items()}
        extra = {}
        if any(r["status"] == "incomplete" for r in results.values()):
            extra = {k: execute(data, program, fuel=12000000) for k,program in PROGRAMS.items()}
        controls = [window_control(data, instance.id, TASK.id, PROGRAMS["earliest"].id, mode)
                    for mode in MODES]
        refined = controls[0]["window"]
        for control in controls:
            check_window(data, control["window"])
            if control["outcome"] != "checked":
                raise AssertionError(control)
        for control in controls[:2]:
            control["declaration"] = f"windowBound{len(cases)}"
            cases.append((data, control["window"]))
        if controls[2]["window"] != refined:
            raise ValueError("inconsistent fixed template")
        controls[2]["declaration"] = controls[0]["declaration"]
        for result in (*results.values(), *extra.values()):
            if result["status"] != "incomplete":
                if not controls[1]["window"]["lower"] == result["machine"] <= refined["lower"] <= result["makespan"]:
                    raise AssertionError("inconsistent bounds")
                result["twice_window"] = result["makespan"] <= 2*refined["lower"]
        records.append(dict(id=row["id"], instance=instance.id, operations=data["count"],
                            primary=results, extended=extra, controls=controls))
    proof_time = perf_counter()
    proof = window_proof(cases)
    proof["seconds"] = perf_counter()-proof_time
    public_start = perf_counter()
    public = b03()
    public["total_seconds"] = perf_counter()-public_start
    # Metadata is used for comparison only, after both algorithms and bounds are fixed.
    references = load(J/"references.json")
    for record in records:
        ref, = (r for r in references if r["name"] == record["id"])
        record["reference_only"] = ref
    if verify(expect=PIN)["current"] != frozen["current"]:
        raise ValueError("changed source during benchmark")
    return dict(schema="orproof.jsp-study.v1", frozen=frozen, manifest=MANIFEST, task=TASK.id,
                evidence="public_transfer", blind=False, algorithm_discovery=False,
                jobs=records, b03=public, proof=proof, seconds=perf_counter()-started,
                host=dict(system=platform.platform(), processor=platform.processor(), python=sys.version,
                          randomization="none", peak_memory="unmeasured", interpreter_threads=1),
                provenance=dict(method="combine_rows@1", contract="agent", dispatch="agent",
                                data="SchedulingLab", capacity_lemma="agent", verification="lean_kernel"))


if __name__ == "__main__":
    print(json.dumps(study(), sort_keys=True, separators=(",", ":")))
