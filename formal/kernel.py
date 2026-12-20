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


def check_module(root, source, declarations):
    if transport.get() is not None:
        if root != ROOT:
            raise RuntimeError("unsupported isolated module")
        result = transport.get()(("check",), source)
        log = result.stdout
    else:
        with tempfile.TemporaryDirectory(dir=root / ".lake") as work:
            path = Path(work) / "Replay.lean"
            path.write_bytes(source.encode("utf-8"))
            result = lake(root, "env", "lean", str(path.relative_to(root)))
            log = result.stdout.replace(str(path.relative_to(root)), "Replay.lean")
    axioms = {name: sorted(filter(None, deps.split(",")))
              for name, deps in re.findall(r"^ORPROOF_AXIOMS ([\w.]+) ?(.*)$", log, re.M)}
    status = "accepted"
    if result.returncode:
        status = ("open" if any(x in log for x in ("type mismatch", "unsolved goals", "omega could not")) else
                  "forbidden_axiom" if "ORPROOF_FORBIDDEN" in log else "lean_error")
    elif set(axioms) != set(declarations):
        status = "incomplete_audit"
    return status, axioms, log
