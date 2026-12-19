"""Rebuild a concrete Lean goal from two data files. Never evaluate user Lean."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from program import INPUTS, Invalid, execute, read, translate

ROOT = Path(__file__).resolve().parent
EXAMPLES = ROOT / "examples"
PORTABLE = ROOT.parent / ".tools" / "lean-4.19.0-windows" / "bin"
DECLS = ("checked", "checkedCorrect", "checkedSafe")


def digest(data):
    return hashlib.sha256(data.encode("utf-8")).hexdigest()


def lean_source(term, contract):
    return f"""import ORProof
open ORProof
def submitted : Program := {term}
def requested : Contract := {contract}

def observe (xs : List Nat) : String :=
  match run submitted xs (xs.length + 1) start with
  | .done v => s!"done:{{v}}"
  | .next s => s!"next:{{s.i}}:{{s.acc}}"
  | .fault => "fault"

#eval IO.println ("ORPROOF_RUN " ++ String.intercalate "," (({INPUTS} : List (List Nat)).map observe))

theorem checked : Certificate submitted requested := ORProof.certifiedPrefix
theorem checkedCorrect : Correct submitted requested := checked.correct
theorem checkedSafe {{xs s}} (r : Reach submitted xs s) :
    invariant xs s ∧ (submitted.guard.test s.i xs.length → s.i < xs.length) :=
  checked.safe r
run_cmd audit `checked
run_cmd audit `checkedCorrect
run_cmd audit `checkedSafe
"""


def lake(root, *args):
    env = os.environ.copy()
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


def verify(root, source):
    with tempfile.TemporaryDirectory(dir=root / ".lake") as work:
        path = Path(work) / "Replay.lean"
        path.write_bytes(source.encode("utf-8"))
        result = lake(root, "env", "lean", str(path.relative_to(root)))
        log = result.stdout.replace(str(path.relative_to(root)), "Replay.lean")
    axioms = {name: sorted(filter(None, deps.split(",")))
              for name, deps in re.findall(r"^ORPROOF_AXIOMS (\w+) (.*)$", log, re.M)}
    runs = re.findall(r"^ORPROOF_RUN (.*)$", log, re.M)
    status = "accepted"
    if result.returncode:
        status = ("open" if "type mismatch" in log or "unsolved goals" in log else
                  "forbidden_axiom" if "ORPROOF_FORBIDDEN" in log else "lean_error")
    elif set(axioms) != set(DECLS) or len(runs) != 1:
        status = "incomplete_audit"
    return dict(status=status, axioms=axioms, lean=runs[0].split(",") if runs else [],
                log=log if status != "accepted" else "")


def check(p, c, root=ROOT, version=None):
    term, contract = translate(p, c)
    source = lean_source(term, contract)
    version = version or build(root)
    outcome = verify(root, source)
    lean = outcome.pop("lean")
    samples = []
    diagnostic = None
    for idx, xs in enumerate(INPUTS):
        actual, issue = execute(p, c, xs)
        samples.append(dict(xs=xs, python=actual, lean=lean[idx] if idx < len(lean) else None))
        diagnostic = diagnostic or issue
    if lean != [s["python"] for s in samples] and outcome["status"] in ("accepted", "open"):
        outcome["status"] = "replay_error"
    if outcome["status"] == "open" and not diagnostic:
        diagnostic = dict(path="/program", goal="supply_certificate", witness=None)
    files = ["ORProof.lean", "ORProof/Core.lean", "ORProof/Prefix.lean", "ORProof/Audit.lean",
             "lakefile.toml", "lake-manifest.json", "lean-toolchain", "program.py", "f0.py"]
    return dict(schema="orproof.f0.report.v1", **outcome, diagnostic=diagnostic,
                program=p, contract=c, target=f"Certificate ({term} : Program) {contract}",
                target_source=source, target_sha256=digest(source), toolchain=version,
                sources={f: digest((root / f).read_text(encoding="utf-8")) for f in files},
                scope="Lean IR only", translation={"json_to_core": "trusted", "core_to_lean": "trusted"},
                python_refinement="open", theorem="checkedCorrect",
                replay=["python", "-B", "formal/f0.py", "<program>", "--contract", "<contract>"],
                samples=samples)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("program", type=Path, nargs="?", default=EXAMPLES / "prefix.json")
    parser.add_argument("--contract", type=Path, default=EXAMPLES / "sum.json")
    args = parser.parse_args()
    try:
        report = check(read(args.program, "/program"), read(args.contract, "/contract"))
    except Invalid as exc:
        report = dict(status="invalid", diagnostic=dict(path=exc.path, reason=str(exc)))
    except (OSError, RuntimeError, subprocess.TimeoutExpired) as exc:
        report = dict(status="environment_error", diagnostic=dict(reason=str(exc)))
    print(json.dumps(report, indent=2))
    return 0 if report["status"] == "accepted" else 1


if __name__ == "__main__":
    sys.exit(main())
