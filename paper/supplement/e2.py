"""Paper E2. Run with Python 3.11 from the clean reference export, via stdin.

Uses the existing interpreter, declared contracts and unmodified Lean proof
packages. This is an experiment driver, with no authority to certify a result.
"""
import json
import random
import re
from tempfile import TemporaryDirectory
import sys
from collections import Counter
from itertools import product
from pathlib import Path

from checks import freeze
from core.analysis import declare_analysis
from core.contracts import declare_contract
from core.math import Diagnostic, load
from core.program import explore, run
from formal import family_graph, kernel
from frontends import task
from tests import test_p7_rolling_program as rolling
from tests import test_p7_schedule_placement as schedule
from tests import test_p7_cover_stack as cover
from tests.cover_oracle import graphs
from tests.p7.unweighted import inputs

ROOT = Path.cwd()
PIN = "c314abae6c6fff95d21205ef6e646f8bc46e6dc1821fb3053739bdc34cd15b0c"
FILES = dict(K="rolling/five-task", S="schedule/task", V="cover/task")
EMPTY = dict(K=dict(n=0, capacity=0, w=[], v=[]), S=dict(n=0, p=[]), V=inputs(0, ()))
# Single replacements in the original source. H and P are prior hypotheses
# (harmful / preserving). They do not control any test or proof outcome.
EDITS = {
    "K1": ("H", "capacity - j", "j - 0"),
    "K2": ("H", "w[i] <= c", "w[i] < c"),
    "K3": ("H", "take[i * stride + c]", "take[c]"),
    "K4": ("H", "room - w[t]", "room - 0"),
    "K5": ("H", "chosen[t] = 1", "chosen[t] = 0"),
    "K6": ("P", "best[c] < offer", "best[c] <= offer"),
    "K7": ("P", "decreases stride - j", "decreases stride - j + 1"),
    "K8": ("P", "Rolling()", "Carry()"),
    "K9": ("H", "take[i * stride + c] = 1", "take[i * stride + c] = 0"),
    "S1": ("H", "2 * bound < 3 * p[k]", "2 * bound < 2 * p[k]"),
    "S2": ("H", "plan[j]", "plan[i]"),
    "S3": ("H", "+ p[j]", "+ p[i]"),
    "S4": ("P", "== best prefer", "== best and (machine == 0 or load[1] < load[0]) prefer"),
    "S5": ("P", "2 * bound < 3 * p[k]", "2 * bound <= 3 * p[k]"),
    "S6": ("P", "MoveFirst()", "ReorderJobs()"),
    "V1": ("H", "== 0 prefer", "== 0 and (edge == 0 or 1 < edge) prefer"),
    "V2": ("H", "== 0 prefer", "== 0 and 1 < m prefer"),
    "V3": ("P", "prefer edge", "prefer 0 - edge"),
    "V4": ("P", "prefer edge", "prefer (2 * edge + 1 - m) * (2 * edge + 1 - m)"),
    "V5": ("P", "prefer edge", "prefer 0"),
}


def candidate(tag, empty=False):
    k = tag[0]
    manifest = load(ROOT / ("examples/p7/" + FILES[k] + ".json"))
    docs = {r: task.source(ROOT, r, v) for r, v in manifest["imports"].items()}
    if tag in EDITS:
        _, old, new = EDITS[tag]
        assert docs["program"].count(old) == 1
        docs["program"] = docs["program"].replace(old, new)
    if empty:
        docs["instance"] = json.dumps(EMPTY[k])
    for r in ("program", "instance"):
        manifest["imports"][r]["sha256"] = kernel.digest(docs[r])
    return task.compile_task(None, manifest, documents=docs), docs


def grid(k):
    for n in range(4 if k == "K" else 5):
        if k == "K":
            for row in product([(0, -2), (0, 1), (1, 0), (1, 2), (2, 3)], repeat=n):
                for w in range(5):
                    yield dict(n=n, capacity=w, w=[a for a, _ in row], v=[b for _, b in row])
        if k == "S":
            for p in product(range(4), repeat=n):
                yield dict(n=n, p=list(p))
    if k == "V":
        for n, edges in graphs(4):
            yield inputs(n, edges)


def evaluate(c, docs, raw=None):
    if raw is None:
        instance, analysis = c.instance, c.analysis
    else:
        instance = c.instance.problem.bind(raw)
        analysis = c.analysis
        if "capacity" in raw:
            contract = declare_contract(instance.problem, json.loads(docs["contract"]), [instance])
            analysis = declare_analysis(contract, json.loads(docs["analysis"]))
    p = c.revision.program
    first = run(p, analysis, instance)
    tree = explore(p, analysis, instance)
    bad = next((x for x in tree["executions"] if x["status"] != "execution_checked"), None)
    evidence = None
    if bad:
        evidence = {k: bad[k] for k in ("actions", "status", "output", "diagnostic", "exit") if k in bad}
    return first.get("output"), tree["status"], evidence, first["status"]


def finite(k):
    orig, docs = candidate(k + "0")
    cases = list(grid(k))
    samples = [random.Random(20261225 + i).sample(range(len(cases)), 10) for i in range(10)]
    ref = [evaluate(orig, docs, raw) for raw in cases + [None]]
    assert all(s == "instance_checked" and v is None for _, s, v, _ in ref)
    for tag in EDITS:
        if tag[0] != k:
            continue
        c, docs = candidate(tag)
        rows = [evaluate(c, docs, raw) for raw in cases + [None]]
        diff = [r[0] is None or r[0] != b[0] for r, b in zip(rows, ref, strict=True)]
        panel = [sum(diff[i] for i in sample) for sample in samples]
        counts = Counter(r[1] for r in rows[:-1])
        diagnostics = Counter(e["diagnostic"]["code"] for _, s, e, _ in rows[:-1]
                              if s == "execution_error")
        witnesses = {}
        for case, (_, status, event, _) in zip(cases, rows[:-1], strict=True):
            if status != "instance_checked" and status not in witnesses:
                witnesses[status] = dict(input=case, evidence=event)
        yield dict(tag=tag, prior=EDITS[tag][0], example_diff=diff[-1], example_status=rows[-1][1],
                   panels=panel, different=sum(diff[:-1]), grid=counts, witnesses=witnesses, diagnostics=diagnostics,
                   preferred=Counter(r[3] for r in rows[:-1]),
                   all_only=sum(r[3] == "execution_checked" and r[1] != "instance_checked"
                                for r in rows[:-1]),
                   checked_panels=[sum(rows[i][1] != "instance_checked" for i in sample)
                                   for sample in samples])


def bundle(k):
    if k == "S":
        return family_graph.package(schedule.PROFILE, schedule.APPROVED)
    if k == "V":
        return family_graph.package(cover.PROFILE, cover.PIN)


def lean(tag, prefix=False):
    k = tag[0]
    c, docs = candidate(tag, empty=True)
    if k == "K":
        code = rolling.source(c, docs["instance"], rolling.observed(c))
        names, ns, local, target = rolling.NAMES, "ORProof.RollingStep.", "dispatch", "contract"
    else:
        b = bundle(k)
        family_graph.context(b[0], c.index())
        execution = run(c.revision.program, c.analysis, c.instance)
        code = family_graph.generate(b, c, execution)
        names, ns = b[0]["declarations"], b[0]["namespace"] + "."
        local, target = ("save" if k == "S" else "layout"), "sourceRatio"
    if prefix:
        # Isolate an unmodified prefix and audit it as its own module.
        # No diagnostic row from a rejected module authorizes reuse.
        if k == "S":
            local = "selectionFromStart"
            last = "run_cmd ORProof.audit `" + ns + local + "\n"
            assert code.count(last) == 1
            code = code[:code.index(last) + len(last)]
        else:
            marker = "theorem caller : CallSite" if k == "K" else "theorem checked : StackPaths.Certified"
            assert code.count(marker) == 1
            code = code[:code.index(marker)] + "end " + ns[:-1] + "\nrun_cmd ORProof.audit `" + ns + local + "\n"
        names = re.findall(r"^run_cmd ORProof.audit `([.\w]+)", code, re.M)
        target = local
    status, audit, log = kernel.audited_module(kernel.ROOT, code, names)
    if status == "accepted":
        assert kernel.valid_audit(names, audit)
    assert ns + local in names and ns + target in names
    # A row in an unsuccessful audit is only a diagnostic, never proof evidence.
    return dict(tag=tag, status=status, local=local, local_row=audit.get(ns + local),
                target=target, target_row=audit.get(ns + target), audited=len(audit), expected=len(names),
                source_digest=kernel.digest(code),
                errors=[s.split("error:", 1)[1][:160] for s in log.splitlines() if "error:" in s][:3])


def controls():
    from orproof.driver import study
    from orproof.cut_modules import crosscheck
    # These are new task manifests. A scope rejection is not a program failure.
    for tag, k, role in [("M0", "V", "problem"), ("M1", "V", "problem"),
                         ("M2", "S", "contract")]:
        manifest = load(ROOT / ("examples/p7/" + FILES[k] + ".json"))
        _, docs = candidate(k + "0")
        if tag != "M0":
            doc = json.loads(docs[role])
            if tag == "M1":
                doc["constraints"] = []
            else:
                doc["guarantees"][0]["bound"][2][-1] = 3
            docs[role] = json.dumps(doc)
            manifest["imports"][role]["sha256"] = kernel.digest(docs[role])
        current = task.compile_task(None, manifest, documents=docs)
        try:
            family_graph.context(bundle(k)[0], current.index())
            result = "matched"
        except Diagnostic as exc:
            result = exc.code
        yield dict(tag=tag, status=result, role=role, digest=kernel.digest(docs[role]))
    with TemporaryDirectory() as directory:
        root = Path(directory)
        for tag, premise in [("P0", " when 0 <= n"), ("P1", ""), ("P2", " when 1 <= n")]:
            text = ("math v1\nfunction twice(n) = 2 * n\nlemma good(n)" +
                    premise + " = n <= twice[n]\n")
            entry = root / (tag + ".orp")
            entry.write_text(text)
            r = study(None, text, root / tag, entry=entry, action="lemmas")
            yield dict(tag=tag, status=r["status"], source=text, revision=r["revision"])
    # Synthetic comparisons exercise only the guard, never a proof or cache.
    for inc in ("accepted", "open", "lean_error"):
        for cold in ("accepted", "open", "lean_error"):
            for equal in (True, False):
                d = {"comparison": (inc, {"t": []}), "work": {}}
                try:
                    crosscheck(d, cold, {"t": [] if equal else ["propext"]}, "")
                    decision = "agree"
                except ValueError as exc:
                    if str(exc) != "incremental and cold proof audits disagree":
                        raise
                    decision = "reject"
                yield dict(tag="guard", inc=inc, cold=cold, equal=equal, status=decision)


def main(phase):
    if freeze.verify(expect=PIN)["status"] != "unchanged":
        raise RuntimeError("expected clean reference export")
    if phase in ("lean", "prefix"):
        kernel.build(kernel.ROOT)
        modules = set(family_graph.MODULES) | {"ORProof.TableLoop", "ORProof.Knapsack",
                                               "ORProof.StackDecode", "ORProof.Audit"}
        for k in "SV":
            modules.update(bundle(k)[0]["modules"])
        kernel.lake(kernel.ROOT, "build", *sorted(modules)).check_returncode()
        for tag in ["K0", "S0", "V0", *EDITS]:
            print(json.dumps(lean(tag, phase == "prefix"), sort_keys=True), flush=True)
    elif phase == "controls":
        for row in controls():
            print(json.dumps(row, sort_keys=True), flush=True)
    elif phase == "finite":
        for k in "KSV":
            for row in finite(k):
                print(json.dumps(row, sort_keys=True), flush=True)
    else:
        raise ValueError(phase)


if __name__ == "__main__":
    main(sys.argv[1])
