"""Run the design audit, current and archived suites, and both F0 receipts."""
import argparse
from contextlib import nullcontext
from hashlib import sha256
from importlib.metadata import version, PackageNotFoundError
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
from tempfile import NamedTemporaryFile
import time

from . import audit_log, freeze, packages, reference_docs
from .trace import ROOT, audit

SUITES = (("main", ".", "tests", "test*.py", 370),
          ("legacy", "legacy", ".", "test*.py", 52),
          ("f0", "formal", ".", "test_f0.py", 6))


def sources(root):
    included = ["README.md", "README.zh-CN.md", "SECURITY.md", "RELEASE.md", "requirements-backend.txt", ".github/workflows/regression.yml"]
    for directory in ("orproof", "benchmarks", "experiments", "archive", "core", "checks", "tests", "frontends", "formal", "library", "examples", "legacy", "docs"):
        for p in (root / directory).rglob("*"):
            if {".lake", "__pycache__", ".venv", ".git"}.intersection(p.relative_to(root).parts):
                continue
            if p.is_file() and (p.suffix in (".py", ".md", ".json", ".lean", ".toml", ".orp") or
                                p.name == "lean-toolchain"):
                included.append(p.relative_to(root).as_posix())
    result = {k: sha256((root/k).read_bytes()).hexdigest() for k in sorted(included)}
    for name, data in reference_docs.snapshot().items():
        result.setdefault(name, sha256(data).hexdigest())
    return result


def check_links(root):
    errors = []
    archived = reference_docs.snapshot()
    pages = {root/"README.md", root/"README.zh-CN.md", root/"SECURITY.md", root/"RELEASE.md",
             root/"paper/README.md", *(root/"docs").rglob("*.md")}
    pages.update(root/name for name in archived if not name.startswith("legacy/"))
    for p in sorted(pages):
        name = p.relative_to(root).as_posix()
        text = p.read_text(encoding="utf8") if p.exists() else archived[name].decode("utf8")
        if p == root/"docs/guides/doc-format.md":
            # The writing guide illustrates links to hypothetical files.
            text = re.sub(r"^```[^\n]*\n.*?^```[ \t]*$", "", text, flags=re.M | re.S)
        for link in re.findall(r"\]\(([^)]+)\)", text):
            if "://" not in link and not (p.parent/link.split("#")[0]).exists():
                # Only archived pages can resolve links against the development snapshot.
                target = Path(os.path.abspath(p.parent/link.split("#")[0]))
                if name in archived and target.is_relative_to(root):
                    key = target.relative_to(root).as_posix()
                    if key in archived or any(k.startswith(key+"/") for k in archived):
                        continue
                errors.append(f"{name}: {link}")
    return errors


def validate_suite(result, minimum, required=()):
    passed = set(result["passed"])
    errors = []
    if result["ran"] < minimum or result["ran"] != len(passed) or len(result["passed"]) != len(passed) or any(
            result[k] for k in ("skipped", "errors", "unexpected", "expected_failures")):
        errors.append(f'expected at least {minimum} distinct successes, ran {result["ran"]}, passed {len(passed)}')
    errors.extend(f"missing passing test {test}" for test in sorted(set(required)-passed))
    return errors


def compare_report(actual, expected):
    return sorted(k for k in set(expected) | set(actual)
                  if k not in expected or k not in actual or
                  json.dumps(actual[k], sort_keys=True) != json.dumps(expected[k], sort_keys=True))


def invoke(folder, *argv, timeout=1800, executable=None):
    proc = subprocess.run([executable or sys.executable, "-B", "-X", "utf8", *argv], cwd=ROOT/folder,
                          stdout=subprocess.PIPE, encoding="utf8", timeout=timeout)
    return proc.returncode, json.loads(proc.stdout)


JSP_MODULE = "tests.test_p7_jsp_replay"


def jsp_interpreter(path):
    """Identify the actual interpreter required by the archived JSP receipts."""
    path = Path(path).resolve(strict=True)
    code, version = invoke(".", "-I", "-c",
        "import json,sys; print(json.dumps([sys.implementation.name,sys.version]))",
        timeout=30, executable=path)
    original = json.loads((ROOT/"tests/p7/receipts/jsp-report.json").read_bytes())["host"]["python"]
    if code or version != ["cpython", original]:
        raise ValueError("JSP replay requires the exact archived Python build")
    return dict(engine=version[0], python=version[1], executable_sha256=sha256(path.read_bytes()).hexdigest())


REPLACE_DELAYS = (0.025, 0.05, 0.1, 0.2, 0.4, 0.8)


def _publish(draft, path):
    """Windows readers may briefly deny delete sharing. Never unlink the old report."""
    for delay in REPLACE_DELAYS:
        try:
            draft.replace(path)
            return
        except OSError as exc:
            if getattr(exc, "winerror", None) not in (5, 32, 33):
                raise
            time.sleep(delay)
    draft.replace(path)


def save(path, report):
    if path is None:
        return
    data = (json.dumps(report, ensure_ascii=True, indent=2, allow_nan=False)+"\n").encode("utf8")
    temp = NamedTemporaryFile(dir=path.parent, delete=False)
    draft = Path(temp.name)
    try:
        with temp:
            temp.write(data)
            temp.flush()
            os.fsync(temp.fileno())
        _publish(draft, path)
    finally:
        draft.unlink(missing_ok=True)
    return sha256(data).hexdigest()


def run_modules(report, output, folder, pattern, *, journal=None, jsp_python=None):
    """Keep completed modules visible even if a later process times out."""
    args = (".", str(ROOT/"checks/suite.py"), folder, pattern)
    code, modules = invoke(*args, "--inventory")
    if code or not isinstance(modules, dict) or not modules:
        raise ValueError("main suite discovery failed")
    names = []
    for module, cases in modules.items():
        if (not re.fullmatch(r"tests(?:\.[a-zA-Z_]\w*)+", module) or
                not isinstance(cases, list) or not cases or
                not all(isinstance(t, str) and t.startswith(module+".") for t in cases)):
            raise ValueError("invalid module inventory: "+module)
        names.extend(cases)
    if len(set(names)) != len(names):
        raise ValueError("duplicate test in main suite discovery")
    if jsp_python is not None:
        if JSP_MODULE not in modules:
            raise ValueError("missing JSP replay module")
        jsp_python = Path(jsp_python).resolve(strict=True)
        report["module_interpreters"] = {JSP_MODULE: jsp_interpreter(jsp_python)}
    report["discovered"] = modules
    total = report["suites"]["main"] = dict(ran=0, passed=[], skipped=[], errors=[],
                                            unexpected=[], expected_failures=[])
    for module, cases in modules.items():
        report["running_module"] = module
        save(output, report)
        if journal:
            journal.record("start", module, cases)
        print("Running "+module, file=sys.stderr, flush=True)
        if module == JSP_MODULE and jsp_python is not None:
            code, row = invoke(*args, "--module", module, executable=jsp_python)
            if jsp_interpreter(jsp_python) != report["module_interpreters"][module]:
                raise ValueError("JSP interpreter changed during replay")
        else:
            code, row = invoke(*args, "--module", module)
        if code:
            if journal:
                journal.record("failed", module, [code,row])
            raise ValueError(f"{module} process exited {code}")
        issues = validate_suite(row, len(cases), cases)
        if set(row["passed"])-set(cases):
            issues.append("unexpected passing test outside discovery")
        if journal:
            journal.record("failed" if issues else "ok", module, [code,row])
        report["errors"].extend(module+": "+issue for issue in issues)
        total["ran"] += row["ran"]
        for key in total.keys()-{"ran"}:
            total[key].extend(row[key])
    del report["running_module"]
    save(output, report)
    return 0, total


def run(report, require_current, expected=None, *, by_module=False, output=None, journal=None,
        jsp_python=None):
    errors = report["errors"]
    initial = report["freeze"] = freeze.verify(expect=expected)
    if initial["status"] != "unchanged":
        errors.append("P7 source drift: "+", ".join((*initial["changed"], *initial["deleted"],
                                                    *initial["prohibited"])))
        return
    trace = audit(require_current=require_current)
    items = trace.pop("items")
    report["trace"] = trace
    report["required_tests"] = {key: row["tests"] for key, row in items.items()}
    required = {test for row in items.values() for test in row["tests"]}
    print(f'Design baseline {trace["baseline"]}: {trace["mapped"]} mappings, absent {trace["absent"]}',
          file=sys.stderr)
    errors.extend(check_links(ROOT))
    z3 = version("z3-solver")
    report["z3"] = z3
    if "z3-solver=="+z3 != (ROOT/"requirements-backend.txt").read_text().strip():
        raise ValueError("install requirements-backend.txt before full regression")
    report["lean_pin"] = (ROOT/"formal/lean-toolchain").read_text().strip()
    local = ROOT/".tools"/("lean-"+report["lean_pin"].split(":v")[-1]+"-windows")/"bin"
    if os.name == "nt" and local.is_dir():
        os.environ["PATH"] = str(local)+os.pathsep+os.environ["PATH"]
    report["sources"] = sources(ROOT)
    if journal:
        journal.bind(report)
    for name, cwd, folder, pattern, minimum in SUITES:
        print(f"Running {name}", file=sys.stderr, flush=True)
        if name == "main" and by_module:
            code, result = run_modules(report, output, folder, pattern, journal=journal, jsp_python=jsp_python)
        else:
            if journal:
                journal.record("start", name, None)
            code, result = invoke(cwd, str(ROOT/"checks/suite.py"), folder, pattern)
        report["suites"][name] = result
        issues = validate_suite(result, minimum, required if name == "main" else ())
        if journal and name != "main":
            journal.record("failed" if code or issues else "ok", name, [code,result])
        if code:
            errors.append(f"{name} process exited {code}")
        errors.extend(name+": "+issue for issue in issues)
    evidence = report["packages"] = packages.check(report["suites"]["main"]["passed"],
                                                  trace["baseline"] == "current")
    errors.extend("missing work package evidence: "+key for key in evidence["missing"])
    for name, expected_code, status in (("prefix", 0, "accepted"), ("broken", 1, "open")):
        if journal:
            journal.record("start", "receipt."+name, None)
        code, actual = invoke(".", "formal/f0.py", f"formal/examples/{name}.json", timeout=300)
        expected = json.loads((ROOT/f"formal/reports/{name}.json").read_bytes())
        diff = compare_report(actual, expected)
        report["reports"][name] = dict(exit_code=code, differences=diff, replay=actual)
        failed = code != expected_code or actual.get("status") != status or diff
        if journal:
            journal.record("failed" if failed else "ok", "receipt."+name, report["reports"][name])
        if failed:
            errors.append(f"F0 {name} exit {code}, status {actual.get('status')}, differences {diff}")
    if sources(ROOT) != report["sources"]:
        errors.append("source tree changed during regression")
    final = freeze.verify(expect=initial["baseline"])
    if final["current"] != initial["current"] or final["documentation"] != initial["documentation"]:
        errors.append("P7 inventory changed during regression")


def collect(args, report):
    """A failed job may leave evidence, never a success summary or success exit code."""
    journal = None
    jsp_python = getattr(args, "jsp_python", None)
    if jsp_python is not None and not args.by_module:
        raise ValueError("--jsp-python requires --by-module")
    if args.audit_log:
        if not (args.output and args.by_module and args.require_current and args.expect and args.runner_id):
            raise ValueError("audit requires output, pinned modular regression and runner identity")
        if args.audit_log.resolve() == args.output.resolve():
            raise ValueError("audit and report must be separate")
        journal = audit_log.Journal(args.audit_log, args.runner_id)
        report.update(schema=audit_log.REPORT, audit=journal.binding)
    elif args.runner_id:
        raise ValueError("runner identity requires audit log")

    with journal or nullcontext():
        if journal:
            journal.record("begin", "regression", journal.binding)
        try:
            run(report, args.require_current, args.expect, by_module=args.by_module,
                output=args.output, journal=journal, jsp_python=jsp_python)
        except (ValueError, OSError, PackageNotFoundError, SyntaxError, subprocess.SubprocessError) as exc:
            report["errors"].append(type(exc).__name__ if journal else str(exc))
        report["status"] = "failed" if report["errors"] else "passed"
        if journal:
            journal.record("aborted" if report["errors"] else "complete", "regression", report)
        try:
            if journal and not report["errors"]:
                audit_log.verify(report, journal.path, journal.head)
            digest = save(args.output, report)
        except (OSError, ValueError) as exc:
            if journal:
                journal.record("unpublished", "regression", type(exc).__name__)
                report["unpublished_head"] = journal.head
            raise
    return digest, journal.head if journal else None


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--require-current", action="store_true")
    parser.add_argument("--by-module", action="store_true",
                        help="discover all main tests, then run each module with its own 1800s timeout")
    parser.add_argument("--jsp-python", type=Path,
                        help="use the archived CPython build for the strict JSP module only")
    parser.add_argument("--expect", help="independent P7 baseline digest")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--audit-log", type=Path, help="new file for the ordered execution journal")
    parser.add_argument("--runner-id", help="64 lowercase hex digits assigned by the review host")
    args = parser.parse_args(argv)
    report = dict(schema="orproof.regression.v1", python=sys.version, platform=platform.platform(),
                  suites={}, reports={}, errors=[], status="running")
    try:
        digest, head = collect(args, report)
    except (ValueError, OSError, KeyError, TypeError) as exc:
        failure = dict(status="failed", errors=[type(exc).__name__], published=False)
        if "unpublished_head" in report:
            failure["audit_head"] = report["unpublished_head"]
        print(json.dumps(failure))
        return 1
    summary = {k: report[k] for k in ("status", "errors", "trace") if k in report}
    if digest:
        summary["sha256"] = digest
    if head:
        summary["audit_head"] = head
    if "freeze" in report:
        summary["freeze"] = {k: report["freeze"][k] for k in ("baseline", "status", "protected")}
    if "packages" in report:
        summary["packages"] = dict(mapped=len(report["packages"]["evidence"]), absent=report["packages"]["absent"])
    summary["tests"] = {k: v["ran"] for k, v in report["suites"].items()}
    summary["reports"] = {k: v["differences"] for k, v in report["reports"].items()}
    print(json.dumps(summary, ensure_ascii=False, indent=2))
    return int(bool(report["errors"]))


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf8")
    sys.exit(main())
