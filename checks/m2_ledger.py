"""Build, run and independently replay the M2 evidence index. Never assign acceptance scores."""
import argparse
import ast
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import json
import multiprocessing
from pathlib import Path
import re
import subprocess
import sys

from checks import reference_docs
from checks import m1, packages, trace
from checks.m1 import ROOT, require, table
from core.math import identity, load, loads

SCHEMA = "orproof.m2-ledger.v1"
REGISTRY = ROOT / "checks/m2_ledger.json"
PACKAGES = {k for k in packages.EXPECTED if k[1] in "2346"}
LAYERS = [f"L{i}" for i in range(1, 10)]
DRIVERS = {"stack_machine", "exact_comparison", "neighborhood_revisions", "family_revisions", "family_evidence",
           "timing", "polynomial", "histories", "bellman", "decomposition", "comparisons"}


def scope(text):
    """Intersect the complete traceability mapping with this milestone's package families."""
    result = set()
    for part in text.split("、"):
        start, *ends = part.split(" 至 ")
        stop = ends[0] if ends else start
        require(len(ends) <= 1 and start[:3] == stop[:3] and start <= stop and
                all(re.fullmatch(r"[PFI]\d-\d\d", k) for k in (start, stop)), "package range")
        result.update(f"{start[:3]}{n:02}" for n in range(int(start[3:]), int(stop[3:])+1))
    return sorted(result & PACKAGES)


def check_methods(names):
    modules = {}
    for name in names:
        require(re.fullmatch(r"tests\.(?:test_\w+|mathlib_polynomial)\.\w+\.test_\w+", name),
                "unreviewed test module")
        module, cls, method = name.rsplit(".", 2)
        if module not in modules:
            source = ROOT / (module.replace(".", "/")+".py")
            tree = ast.parse(source.read_bytes())
            modules[module] = Counter((c.name, f.name) for c in tree.body if isinstance(c, ast.ClassDef)
                                      for f in c.body if isinstance(f, ast.FunctionDef))
        require(modules[module][cls, method] == 1, "missing or ambiguous test "+name)


def validate(registry, plan, requirements):
    steps = table(plan, "1-5-1", 3)
    extensions = {row[0]: row[2] for row in table(plan, "6-7-1", 4)}
    stamp = identity("m2.criteria.v1", [m1.criteria(plan, requirements), steps, table(plan, "6-7-1", 4)])
    require(registry["criteria"] == stamp and len(steps) == len(extensions) == 7, "M2 criteria drift")
    layers, cases = registry["layers"], registry["cases"]
    require(set(layers) == set(LAYERS) and all(p and len(set(p)) == len(p) for p in layers.values())
            and set().union(*layers.values()) == PACKAGES, "M2 package allocation")
    seen, inputs, names = [], {}, set()
    for key, case in cases.items():
        require(re.fullmatch("[a-z][a-z_]*", key) and key != "index", "case name")
        owners = case["layers"]
        require(owners and len(owners) == len(set(owners)) and set(owners) <= set(layers), "case layers")
        require(all(type(case[k]) is str and case[k].strip() for k in ("goal", "reject", "trust"))
                and case["positive"] != case["negative"], "case polarity or trust")
        names.update((case["positive"], case["negative"]))
        if "array_facts" in case:
            require(case["array_facts"] is True and case.get("driver") == "family_evidence",
                    "array facts require a family proof")
        if "extension" in case:
            require(case["step"] == "M2.6" and "driver" in case, "extension evidence")
            seen.append(case["extension"])
        files = case["inputs"]
        require(files and len(files) == len(set(files)), "input list")
        for path in files:
            require(re.fullmatch(r"examples/(?:[\w-]+/)*[\w-]+\.(?:json|orp)", path), "case input")
            inputs[path] = sha256((ROOT/path).read_bytes()).hexdigest()
        if "driver" in case:
            require(case["driver"] in DRIVERS and (case["driver"] == "comparisons" or len(files) <= 2)
                    and type(case["expected"]) is dict and case["expected"], "case verifier")
            if case["driver"] == "family_evidence":
                require(re.fullmatch(r"[a-zA-Z0-9_]+\.json", case["profile"])
                        and re.fullmatch("[0-9a-f]{64}", case["profile_pin"]), "reviewed proof package")
    require(Counter(seen) == Counter(extensions.keys()), "extension roster")
    require(set().union(*(c["layers"] for c in cases.values())) == set(layers), "unexercised layer")
    require({c["step"] for c in cases.values()} == {f"M2.{i}" for i in range(2, 7)}, "missing step")
    return steps, extensions, inputs, names


def prepare(pin):
    require(re.fullmatch("[0-9a-f]{64}", pin), "source pin")
    version, previous, _ = m1.prepare(pin)
    registry = load(REGISTRY)
    plan, requirements = [reference_docs.text(ROOT/"docs"/name)
                          for name in ("implementation-plan.md", "requirements.md")]
    steps, extensions, inputs, names = validate(registry, plan, requirements)
    evidence = packages.check([], True)["evidence"]
    work = {}
    for key in sorted(PACKAGES):
        row = evidence[key]
        names.update(row["tests"])
        work[key] = dict(criterion=row["criterion"], tests=row["tests"])
    check_methods(names)

    items = {}
    for key, row in trace.audit(require_current=True)["items"].items():
        refs, criterion = row["source"]["plan"]
        items[key] = dict(title=row["title"], plan=refs, criterion=criterion, packages=scope(refs),
                          tests=row["tests"], limit=row["limit"], review="open")
    deadlines = {key: stage for stage, ids, _ in table(plan, "5-5-1", 3) for key in ids.split("、")}
    safety = {}
    for row in requirements.splitlines():
        if re.match(r"^\| S\d", row):
            key, title, rule, negative, refs = [v.strip() for v in row.strip("|").split("|")]
            stage = deadlines[key]
            safety[key] = dict(title=title, rule=rule, negative=negative, requirements=refs.split("、"),
                               first=stage, due=stage in ("M1", "M2"),
                               review="paused" if key == "S17" else "open")
    require(set(safety) == m1.DUE, "safety coverage")
    layers = {}
    for tag, row in zip(LAYERS, table(plan, "5-2-1", 6)):
        refs = previous["layers"][row[0]]["requirements"]
        layers[tag] = dict(title=row[0], criterion=row[2], requirements=refs,
                           safety=sorted(k for k, v in safety.items() if set(v["requirements"]) & set(refs)),
                           packages=registry["layers"][tag],
                           cases=sorted(k for k, v in registry["cases"].items() if tag in v["layers"]))
    return dict(version=version, criteria=registry["criteria"], steps=steps, extensions=extensions,
                layers=layers, safety=safety, requirements=items, packages=work, cases=registry["cases"],
                tests=sorted(names), inputs=inputs, historical="rerun_with_current_inputs_and_dependencies",
                remaining=["M1_acceptance", "independent_review", "layer_scores", "requirement_review",
                           "package_review", "safety_applicability_and_evidence", "full_regression", "baseline_review"])


def command(case, pin, path, digest):
    """Commands use only the locally verified registry, never paths or commands from a receipt."""
    replay = digest is not None
    args = ["replay" if replay else "run", "--report", str(path)]
    driver = case["driver"]
    if driver == "comparisons":
        return ["checks.m2", *args, "--expect", pin] + (["--digest", digest] if replay else [])
    task, *candidate = case["inputs"]
    if driver == "family_evidence":
        args.extend(["--profile", case["profile"], "--profile-pin", case["profile_pin"]])
        if case.get("array_facts"):
            args.append("--array-facts")
        if candidate:
            args.extend(["--changes", candidate.pop()])
    return ["frontends."+driver, *args, task, "--baseline", pin] + (
        ["--candidate", candidate[0]] if candidate else []) + (["--expect", digest] if replay else [])


def matches(result, expected):
    for path, target in expected.items():
        value = result
        for part in path.split("."):
            if type(value) is list and part.isdecimal() and int(part) < len(value):
                value = value[int(part)]
            elif type(value) is dict and part in value:
                value = value[part]
            else:
                return False
        if identity("value", value) != identity("value", target):
            return False
    return True


def check_file(path, digest):
    require(type(digest) is str and re.fullmatch("[0-9a-f]{64}", digest), "receipt pin")
    require(path.is_file() and not path.is_symlink(), "missing receipt "+path.name)
    report = load(path)
    require(type(report) is dict and type(report.get("schema")) is str
            and identity(report["schema"], report) == digest, "receipt drift "+path.name)


def execute_case(case, pin, path, digest):
    args = command(case, pin, path, digest)
    try:
        process = subprocess.run([sys.executable, "-B", "-X", "utf8", "-m", *args], cwd=ROOT,
                                 stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=1800)
        result = loads(process.stdout.decode("utf8"))
        if process.returncode:
            return dict(status="failed", reason="verifier_rejected", code=process.returncode)
        status = result.pop("status")
        actual = result.pop("digest")
        require(status == ("recorded" if digest is None else "replayed") and
                result.get("acceptance") == "open" and (digest is None or digest == actual), "receipt")
        check_file(path, actual)
        return dict(status="observed" if matches(result, case["expected"]) else "failed",
                    digest=actual, file=path.name, result=result)
    except (KeyError, AttributeError, TypeError, OSError, ValueError, RecursionError, subprocess.TimeoutExpired) as exc:
        return dict(status="failed", reason=type(exc).__name__)


def groups(plan):
    modules = defaultdict(list)
    for name in plan["tests"]:
        modules[name.split(".")[1]].append(name)
    return dict(modules)


def drivers(plan):
    return {k: v for k, v in plan["cases"].items() if "driver" in v}


def collect(plan, directory, saved, workers):
    version = plan["version"]
    with ProcessPoolExecutor(max_workers=workers, mp_context=multiprocessing.get_context("spawn")) as pool:
        checks = {k: pool.submit(execute_case, case, version["baseline"], directory/(k+".json"),
                                 saved["reports"][k]["digest"] if saved is not None else None)
                  for k, case in drivers(plan).items()}
        tests = {k: pool.submit(m1.collect, version, names, "portable") for k, names in groups(plan).items()}
        return ({k: job.result() for k, job in tests.items()}, {k: job.result() for k, job in checks.items()})


def combine(plan, runs, reports):
    suites = groups(plan)
    require(set(runs) == set(suites) and set(reports) == set(drivers(plan)), "incomplete index")
    failed, outcomes = [], {}
    for key, names in suites.items():
        run = runs[key]
        outcomes.update(m1.check_run(plan["version"], names, "portable", run, identity(m1.RUN, run)))
        if run["status"] != "observed":
            failed.append(key)
    require(set(outcomes) == set(plan["tests"]), "missing test")
    gaps = {}
    for tag, layer in plan["layers"].items():
        tests = {n for k in layer["packages"] for n in plan["packages"][k]["tests"]}
        tests.update(plan["cases"][k][p] for k in layer["cases"] for p in ("positive", "negative"))
        gaps[tag] = dict(score=None, tests=sorted(n for n in tests if outcomes[n] != "passed"),
                         modules=sorted({n.split(".")[1] for n in tests} & set(failed)),
                         reports=sorted(k for k in layer["cases"] if k in reports and
                                        reports[k]["status"] != "observed"))
    bad = sorted(k for k, r in reports.items() if r["status"] != "observed")
    return dict(schema=SCHEMA, plan=plan, runs=runs, reports=reports, gaps=gaps,
                failed_modules=sorted(failed), failed_reports=bad, counts=dict(Counter(outcomes.values())),
                status="failed" if failed or bad else "observed", acceptance="open")


def restore(plan, directory, digest):
    saved = load(directory/"index.json")
    require(identity(SCHEMA, saved) == digest and saved["schema"] == SCHEMA
            and identity("plan", saved["plan"]) == identity("plan", plan), "wrong digest or plan")
    require(saved["status"] == "observed" and set(saved["reports"]) == set(drivers(plan)),
            "only complete observations can be replayed")
    for key, row in saved["reports"].items():
        check_file(directory/(key+".json"), row["digest"])
    return saved


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("op", choices=("plan", "run", "replay"))
    parser.add_argument("--baseline", required=True)
    parser.add_argument("--directory", type=Path)
    parser.add_argument("--expect", help="separately retained index digest")
    parser.add_argument("--workers", type=int, choices=range(1, 9), default=4)
    args = parser.parse_args(argv)
    try:
        require((args.op == "plan") == (args.directory is None)
                and (args.op == "replay") == (args.expect is not None), "directory or replay pin")
        plan = prepare(args.baseline)
        if args.op == "plan":
            print(json.dumps(dict(plan=plan, status="planned", acceptance="open"), ensure_ascii=False))
            return 0
        directory = args.directory.resolve()
        require(ROOT not in directory.parents or ROOT/".tools" in directory.parents, "use .tools or external output")
        saved = None
        if args.op == "run":
            directory.mkdir()
        else:
            saved = restore(plan, directory, args.expect)
        result = combine(plan, *collect(plan, directory, saved, args.workers))
        require(prepare(args.baseline) == plan, "inputs or version changed during run")
        for key, row in result["reports"].items():
            if "digest" in row:
                check_file(directory/(key+".json"), row["digest"])
        digest = identity(SCHEMA, result)
        if saved is not None:
            require(digest == args.expect, "fresh evidence differs")
        else:
            with (directory/"index.json").open("x", encoding="utf8", newline="\n") as out:
                json.dump(result, out, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
                out.write("\n")
        print(json.dumps(dict(operation=args.op, digest=digest, reports=len(result["reports"]),
                              **{k: result[k] for k in ("status", "acceptance", "counts",
                                                        "failed_modules", "failed_reports")})))
        return int(result["status"] != "observed")
    except (OSError, ValueError, RuntimeError, KeyError, AttributeError, TypeError, RecursionError) as exc:
        print(json.dumps(dict(status="rejected", acceptance="open", reason=str(exc) if
                              isinstance(exc, trace.Invalid) else type(exc).__name__)))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
