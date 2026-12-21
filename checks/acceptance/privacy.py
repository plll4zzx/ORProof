"""Inspect synthetic task CLI failures without exporting the input or raw output."""
from hashlib import sha256
import json
from pathlib import Path
import secrets
import subprocess
import sys
from tempfile import TemporaryDirectory

from .oracle import require

CASES = {
    "missing": (1, "FileNotFoundError", None),
    "option": (2, "E_ARGUMENT", "/arguments"),
    "field": (1, "E_UNKNOWN", "/"),
    "schema": (1, "E_SCHEMA", "/schema"),
    "duplicate": (1, "E_DUPLICATE", "/task"),
    "import": (1, "E_UNKNOWN", "/imports"),
}


def run(root):
    marker = "Private_" + secrets.token_hex(16)
    base = json.loads((root/"examples/tasks/schedule.json").read_bytes())
    payloads = {
        "field": json.dumps(dict(base, **{marker: 0})),
        "schema": json.dumps(dict(base, schema=marker)),
        "duplicate": '{"'+marker+'":1,"'+marker+'":2}',
        "import": json.dumps(dict(base, imports=dict(base["imports"], **{marker: 0}))),
    }
    cases = {}
    program = "import sys,runpy;sys.path.insert(0,'.');runpy.run_module('frontends.task',run_name='__main__')"
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/(marker+".json")
        report = Path(tmp)/"out.json"
        for key, (exit_code, code, location) in CASES.items():
            if key in payloads:
                path.write_text(payloads[key], encoding="utf8")
            cmd = [sys.executable, "-I", "-B", "-X", "utf8", "-c", program, "run", str(path),
                   "--report", str(report)]
            if key == "option":
                cmd.append("--"+marker)
            process = subprocess.run(cmd, cwd=root, capture_output=True, timeout=90)
            out, err = process.stdout, process.stderr
            require(process.returncode == exit_code and not report.exists(), "unexpected task effect "+key)
            expected = (dict(status="open", error=code) if location is None else
                        dict(status="rejected", diagnostic=dict(code=code, path=location, redacted=True)))
            raw, other = (err, out) if exit_code == 2 else (out, err)
            try:
                exact = not other and json.loads(raw) == expected
            except (ValueError, UnicodeError):
                exact = False
            cases[key] = dict(stdout=marker.encode() in out, stderr=marker.encode() in err,
                              exit=process.returncode, matches=exact, report=False)
    return dict(marker_sha256=sha256(marker.encode()).hexdigest(), cases=cases)


def failures(row):
    require(set(row) == {"marker_sha256","cases"} and set(row["cases"]) == set(CASES),
            "incomplete task privacy checks")
    failed = []
    for key, item in row["cases"].items():
        require(set(item) == {"exit","stdout","stderr","report","matches"} and
                type(item["exit"]) is int and item["exit"] == CASES[key][0] and
                all(type(item[k]) is bool for k in ("stdout","stderr","report","matches")),
                "invalid task privacy observation")
        if item["stdout"] or item["stderr"] or item["report"] or not item["matches"]:
            failed.append(key)
    return failed
