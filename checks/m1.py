"""Collect M1 test evidence. No automatic scoring, safety sign-off or release."""
import argparse
from collections import Counter
from contextlib import redirect_stdout
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import re
import sys
import unittest

from checks import freeze, packages, trace
from core.math import identity, load

ROOT = trace.ROOT
REGISTRY = "checks/m1.json"
RUN = "orproof.m1-run.v1"
SUMMARY = "orproof.m1-evidence.v1"
NATIVE = "tests.guarded_linux."
STATES = {"passed", "failed", "error", "skipped", "unexpected", "expected_failure", "not_run"}
DUE = {f"S{i:02}" for i in range(1,36)}


def require(condition, message):
    if not condition:
        raise trace.Invalid(message)


def table(text, caption, width):
    require(text.count("Table "+caption+". ") == 1, "missing or duplicate table "+caption)
    lines = text.split("Table "+caption+". ",1)[1].split("\n\n",2)[1].splitlines()
    rows = [[v.strip() for v in line.strip("|").split("|")] for line in lines]
    require(all(line.startswith("|") and line.endswith("|") for line in lines)
            and all(len(row) == width and all(row) for row in rows), "malformed table "+caption)
    return rows[2:]


def criteria(plan, requirements):
    # Freeze scoring, deliverables, the safety schedule and all security clauses.
    sections = [plan.split("### 5.2 ",1)[1].split("\n## 6. ",1)[0],
                requirements.split("## 8. ",1)[1]]
    return identity("m1.criteria", sections)


def validate(registry, plan, ledger, requirements):
    require(registry["schema"] == "orproof.m1-plan.v1" and
            registry["criteria"] == criteria(plan, requirements), "acceptance criteria drift")
    layers = registry["layers"]
    matrix, ownership = table(plan,"5-2-1",6), table(ledger,"1-1-2",5)
    require(len(matrix) == len(ownership) == len(layers) == 9 and
            list(layers) == [row[0] for row in matrix], "layer roster")
    need = set()
    owners = []
    for row, owner in zip(matrix,ownership):
        layer = layers[row[0]]
        require(owner[0] == row[0] and owner[3] == "≥80%" and row[1] == layer["criterion"]
                and owner[1].split("、") == layer["requirements"], "layer binding "+row[0])
        owners.extend(layer["requirements"])
        require(layer["packages"] and set(layer["packages"]) <= packages.EXPECTED, "package binding")
        for kind in ("positive", "negative"):
            ids = layer[kind]
            require(ids and len(ids) == len(set(ids)), "empty or repeated "+kind)
            need.update(ids)
    require(Counter(owners) == Counter(trace.IDS), "wrong requirement owners")

    deadlines = [(key,stage) for stage,ids,_ in table(plan,"5-5-1",3) for key in ids.split("、")]
    require(Counter(k for k,_ in deadlines) == Counter(DUE), "safety allocation")
    schedule = dict(deadlines)
    safety = registry["safety"]
    require(len(safety) == 17 and set(safety) == {k for k in schedule if schedule[k]=="M1"},
            "first review scope")
    controls = {}
    for line in requirements.splitlines():
        if re.match(r"^\| S\d", line):
            key, name, _, _, refs = [v.strip() for v in line.strip("|").split("|")]
            require(key not in controls and set(refs.split("、")) <= set(trace.IDS), "safety criteria")
            controls[key] = name
    seen = set()
    for line in ledger.splitlines():
        if not re.match(r"^\| S\d", line):
            continue
        key, name, stage, links, gap, status = [v.strip() for v in line.strip("|").split("|")]
        require(key not in seen and controls.get(key) == name and schedule.get(key) == stage and gap
                and status in {"待验收","通过","未通过","已失效","不适用"}
                and (status == "待验收" or "](" in gap) and (links != "待补" or status != "通过"),
                "safety ledger "+key)
        seen.add(key)
        if stage != "M1":
            continue
        expected = []
        for ref in safety[key]:
            mod, _, method = ref.rsplit(".",2)
            expected.append(f"[{method}](../{mod.replace('.', '/')}.py)")
        if key == "S02":
            expected.insert(0, "[audit](../formal/ORProof/Audit.lean)")
        require(safety[key] and len(expected) == len(set(expected)) and
                links.split("、") == expected, "unreviewed safety tests "+key)
        need.update(safety[key])
    require(seen == set(controls) == DUE, "safety coverage")
    require(all(re.fullmatch(r"tests\.(?:\w+\.)+\w+\.test_\w+", name) for name in need),
            "invalid test identifier")
    return sorted(need)


def prepare(pin):
    receipt = freeze.verify(expect=pin)
    require(receipt["status"] == "unchanged", "source drift")
    trace.audit(require_current=True)
    packages.check([], True)
    registry = load(ROOT/REGISTRY)
    texts = [(ROOT/"docs"/(name+".md")).read_text(encoding="utf8")
             for name in ("implementation-plan","development-status","requirements")]
    names = validate(registry, *texts)
    version = dict(baseline=pin, inventory=receipt["current"],
                   docs=identity("m1.docs", receipt["documentation"]),
                   criteria=registry["criteria"], toolchain=(ROOT/"formal/lean-toolchain").read_text().strip())
    return version, registry, names


def select(names, suite):
    require(suite in ("portable","linux"), "invalid suite")
    chosen = [n for n in names if n.startswith(NATIVE) == (suite=="linux")]
    require(chosen, "empty suite")
    return chosen


class Observations(unittest.TestResult):
    """Do not export traceback text, input values or raw child output."""
    def __init__(self, names):
        super().__init__()
        self.observed = dict.fromkeys(names, "not_run")
        self.incidents = []

    def record(self, case, status):
        key = case.id()
        if key not in self.observed or self.observed[key] != "not_run":
            self.incidents.append(status)
        else:
            self.observed[key] = status

    def addSuccess(self, test):
        self.record(test, "passed")

    def addSkip(self, test, reason):
        self.record(test, "skipped")

    def addError(self, test, err):
        self.record(test, "error")

    def addFailure(self, test, err):
        self.record(test, "failed")

    def addExpectedFailure(self, test, err):
        self.record(test, "expected_failure")

    def addUnexpectedSuccess(self, test):
        self.record(test, "unexpected")

    def addSubTest(self, test, subtest, err):
        if err is not None:
            self.record(test, "failed" if issubclass(err[0], test.failureException) else "error")


def status(states, incidents):
    if incidents or not states or any(s != "passed" for s in states.values()):
        return "failed"
    return "observed"


def collect(version, names, suite):
    chosen = select(names,suite)
    result = Observations(chosen)
    cases = unittest.defaultTestLoader.loadTestsFromNames(chosen)
    with open(os.devnull, "w") as stream, redirect_stdout(stream):
        cases.run(result)
    runtime = dict(system=platform.system(), machine=platform.machine(), python=platform.python_version())
    return dict(schema=RUN, suite=suite, version=version, runtime=runtime, tests=result.observed,
                incidents=result.incidents, ran=result.testsRun, acceptance="open",
                status=status(result.observed,result.incidents))


def check_run(version, names, suite, row, digest):
    require(identity(RUN,row) == digest, "receipt digest")
    require(set(row) == {"schema","suite","version","runtime","tests","incidents","ran","acceptance","status"}
            and row["schema"] == RUN and row["suite"] == suite and row["acceptance"] == "open"
            and row["version"] == version, "wrong receipt scope or version")
    require(set(row["runtime"]) == {"system","machine","python"} and
            all(type(s) is str and s for s in row["runtime"].values()), "runtime identity")
    chosen = select(names,suite)
    tests, incidents = row["tests"], row["incidents"]
    require(set(tests) == set(chosen) and set(tests.values()) <= STATES and
            type(incidents) is list and set(incidents) <= STATES, "incomplete or invalid outcomes")
    require(row["status"] == status(tests, incidents) and type(row["ran"]) is int and row["ran"] >= 0 and
            (row["status"] == "failed" or row["ran"] == len(chosen)), "invalid test count or outcome")
    if suite == "linux" and row["status"] == "observed":
        require(row["runtime"]["system"] == "Linux" and row["runtime"]["machine"] == "x86_64",
                "wrong native runtime")
    return tests


def combine(version, registry, names, receipts):
    require(set(receipts) == {"portable","linux"}, "both suites required")
    tests = {}
    inputs = {}
    for suite in ("portable","linux"):
        row, digest = receipts[suite]
        tests.update(check_run(version,names,suite,row,digest))
        inputs[suite] = dict(digest=digest, runtime=row["runtime"], status=row["status"],
                             incidents=row["incidents"])
    def missing(ids):
        return [key for key in ids if tests[key] != "passed"]

    layers = {name: dict(layer, score=None, missing=missing(layer["positive"]+layer["negative"]))
              for name,layer in registry["layers"].items()}
    safety = {key: dict(tests=checks, missing=missing(checks), acceptance="open")
              for key,checks in registry["safety"].items()}
    passed = all(info["status"] == "observed" for info in inputs.values())
    return dict(schema=SUMMARY, milestone="M1", version=version, runs=inputs, tests=tests,
                layers=layers, safety=safety, applicability_review=sorted(DUE),
                status="observed" if passed else "failed", acceptance="open",
                remaining=["independent_review","side_effects","full_regression","layer_grades",
                           "safety_acceptance","requirements_and_packages"])


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("op", choices=("portable","linux","combine"))
    parser.add_argument("--expect", required=True, help="externally retained freeze baseline")
    parser.add_argument("--output", type=Path, required=True)
    for suite in ("portable","linux"):
        parser.add_argument("--"+suite, nargs=2, metavar=("FILE","DIGEST"))
    args = parser.parse_args(argv)
    try:
        version, registry, names = prepare(args.expect)
        if args.op == "combine":
            require(args.portable and args.linux, "both independent receipts required")
            pairs = {k:(load(Path(p)),d) for k,(p,d) in
                     (("portable",args.portable), ("linux",args.linux))}
            data = combine(version, registry, names, pairs)
        else:
            require(not args.portable and not args.linux, "unexpected prior receipt")
            data = collect(version,names,args.op)
        require(prepare(args.expect)[0] == version, "inventory changed during review")
        digest = identity(data["schema"],data)
        with args.output.open("x", encoding="utf8", newline="\n") as out:
            json.dump(data,out,ensure_ascii=False,indent=2)
            out.write("\n")
        print(json.dumps(dict(status=data["status"], acceptance="open",
                              tests=Counter(data["tests"].values()), digest=digest)))
        return int(data["status"] != "observed")
    except (ValueError, TypeError, OSError, KeyError, IndexError, AttributeError, RecursionError) as exc:
        print(json.dumps(dict(status="rejected",reason=str(exc) if isinstance(exc,trace.Invalid)
                              else type(exc).__name__,acceptance="open")))
        return 1


if __name__ == "__main__":
    sys.exit(main())
