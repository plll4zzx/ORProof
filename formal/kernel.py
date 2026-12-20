"""Build pinned semantics and ask Lean to check a generated module with an exact audit list."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
from contextvars import ContextVar

ROOT = Path(__file__).resolve().parent
PORTABLE = ROOT.parent / ".tools" / "lean-4.19.0-windows" / "bin"
transport = ContextVar("lean_transport", default=None)
# Mirror the kernel-side policy in ORProof/Audit.lean at every receipt boundary.
APPROVED_AXIOMS = frozenset(("propext", "Quot.sound", "Classical.choice"))
NAME = re.compile(r"[\w']+(?:\.[\w']+)*")
MARKER = "ORPROOF_AXIOMS"


def digest(data):
    return hashlib.sha256(data.encode("utf-8")).hexdigest()


def lake(root, *args, module_dir=None):
    if transport.get() is not None:
        if root != ROOT or module_dir is not None:
            raise RuntimeError("unsupported isolated build")
        return transport.get()(args)
    env = os.environ.copy()
    if module_dir is not None:
        env["LEAN_PATH"] = str(module_dir)
    if os.name == "nt" and PORTABLE.is_dir():
        env["PATH"] = str(PORTABLE) + os.pathsep + env["PATH"]
        binary = str(PORTABLE / "lake.exe")
    else:
        binary = "lake"
    return subprocess.run([binary, *args], cwd=root, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8", timeout=120)


def build(root):
    version = lake(root, "env", "lean", "--version")
    pin = (root / "lean-toolchain").read_text().strip().split(":v")[-1]
    if version.returncode or not version.stdout.strip().startswith(f"Lean (version {pin},"):
        raise RuntimeError("toolchain mismatch: " + version.stdout)
    built = lake(root, "build", "ORProof")
    if built.returncode:
        raise RuntimeError(built.stdout)
    return version.stdout.strip()


def valid_declarations(names):
    return (not isinstance(names, str) and bool(names) and all(type(k) is str and NAME.fullmatch(k) for k in names)
            and len(names) == len(set(names)))


def audit_result(code, log, declarations):
    """Validate the whole transcript, keeping failed rows only as diagnostic hints."""
    if type(log) is not str:
        return "lean_error", {}
    names = () if isinstance(declarations, str) else tuple(declarations)
    axioms = {}
    malformed = not valid_declarations(names)
    forbidden = "ORPROOF_FORBIDDEN" in log
    for line in log.splitlines():
        if not line.lstrip().startswith(MARKER):
            continue
        prefix, _, row = line.partition(" ")
        name, delimiter, raw = row.partition(" ")
        deps = raw.split(",") if raw else []
        if (prefix != MARKER or not delimiter or not NAME.fullmatch(name) or name in axioms
                or len(deps) != len(set(deps)) or any(not NAME.fullmatch(d) for d in deps)):
            malformed = True
            continue
        axioms[name] = sorted(deps)
        forbidden |= not APPROVED_AXIOMS.issuperset(deps)
    if type(code) is not int:
        status = "lean_error"
    elif code:
        # Lean may insert sorryAx while recovering from an unsolved goal.
        status = ("open" if any(x in log for x in ("type mismatch", "unsolved goals", "omega could not")) else
                  "forbidden_axiom" if forbidden else "lean_error")
    elif forbidden:
        status = "forbidden_axiom"
    elif malformed or set(axioms) != set(names):
        status = "incomplete_audit"
    else:
        status = "accepted"
    return status, axioms


def valid_audit(names, axioms):
    """Only complete canonical audits of the current declaration list may be cached."""
    return (valid_declarations(names) and type(axioms) is dict and set(axioms) == set(names)
            and all(type(deps) is list and all(type(d) is str and d in APPROVED_AXIOMS for d in deps)
                    and deps == sorted(set(deps)) for deps in axioms.values()))


def _checked_result(result, names):
    """Check the backend's success claim against the declaration transcript."""
    if type(result) is tuple and len(result) == 3:
        status, axioms, log = result
        if type(status) is str and type(axioms) is dict and type(log) is str:
            if status in ("open", "lean_error", "incomplete_audit", "forbidden_axiom"):
                return result
            if (status == "accepted" and valid_audit(names, axioms)
                    and audit_result(0, log, names) == (status, axioms)):
                return result
    return "unknown", {}, "invalid_evidence"


def audited_module(root, source, declarations, *, backend=None):
    """Authorize a result only after comparing the complete audit with the requested names.

    The runner owns process exit and timeout handling. A transport error is
    not a mathematical failure. Propagate it to the calling policy, and never
    pass arbitrary backend verdicts through to domain-level status fields.
    """
    names = () if isinstance(declarations, str) else tuple(declarations)
    if not valid_declarations(names):
        return "incomplete_audit", {}, "Expected nonempty, distinct Lean declaration names"
    run = check_module if backend is None else backend
    return _checked_result(run(root, source, names), names)


def check_module(root, source, declarations):
    """Raw process adapter. Domain code consumes audited_module, never this tuple directly."""
    declarations = () if isinstance(declarations, str) else tuple(declarations)
    if not valid_declarations(declarations):
        return "incomplete_audit", {}, "Expected nonempty, distinct Lean declaration names"
    if transport.get() is not None:
        if root != ROOT:
            raise RuntimeError("unsupported isolated module")
        result = transport.get()(("check", *declarations), source)
        path = None
    else:
        with tempfile.TemporaryDirectory(dir=root / ".lake") as work:
            path = Path(work) / "Replay.lean"
            path.write_bytes(source.encode("utf-8"))
            result = lake(root, "env", "lean", str(path.relative_to(root)))
    log = getattr(result, "stdout", None)
    if type(log) is not str:
        return "lean_error", {}, "Missing Lean output"
    if path is not None:
        log = log.replace(str(path.relative_to(root)), "Replay.lean")
    status, axioms = audit_result(getattr(result, "returncode", None), log, declarations)
    return status, axioms, log
