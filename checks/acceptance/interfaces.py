"""Probe the frozen public entry points independently of their test runner."""
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

SCOPES = ("quartic", "quadratic", "expected", "online", "inventory", "single-item", "facility")


def invoke():
    sys.path.insert(0, str(Path.cwd()))
    from frontends.task import main
    output = []
    for args in json.load(sys.stdin):
        out = StringIO()
        with redirect_stdout(out):
            code = main(args)
        output.append([code, json.loads(out.getvalue())])
    print(json.dumps(output))


def _run(root, requests):
    command = [sys.executable, "-I", "-B", "-X", "utf8", str(Path(__file__).resolve())]
    result = subprocess.run(command, input=json.dumps(requests).encode(), cwd=root, capture_output=True,
                            timeout=120, check=True)
    records = json.loads(result.stdout)
    if len(records) != len(requests):
        raise ValueError("interface result count")
    return records


def _expect(condition, location):
    if not condition:
        raise ValueError("interface mismatch at "+location)


def _rat(n, d=1):
    return {"rat":[n,d]}


def check_scope(name, model, records):
    (ok, info), (refused, denial), (forged, invalid) = records
    _expect(ok == 0 and info["gaps"] and info["model"] == model and
            (info["formal"],info["program"],info["publication"]) == ("open","not_compiled","withheld"),
            name+"/scope")
    _expect(refused == forged == 1 and denial["status"] == invalid["status"] == "rejected" and
            denial["diagnostic"]["code"] == "E_MISSING" and denial["diagnostic"]["path"] == "/imports" and
            invalid["diagnostic"]["code"] == "E_UNKNOWN", name+"/refusal")
    r = info["result"]
    if name == "quartic":
        valid = r["stationary"] and r["value"] == _rat(1) and r["global_status"] == "refuted"
    elif name == "quadratic":
        valid = (r["convexity"] == "nonnegative_second_derivative" and r["global_status"] == "open"
                 and "iteration_and_stopping_evidence" in info["gaps"])
    elif name == "expected":
        valid = r["mass"] == _rat(1) and r["policies"] == 3 and [p["value"] for p in r["front"]] == [[_rat(1)]]
    elif name == "online":
        valid = r["information"]["q"]["classes"] == [[0,1]] and r["front"][0]["value"] == [_rat(1)]
    elif name == "inventory":
        valid = [p["value"] for p in r["front"]] == [
            [_rat(0),_rat(1)], [_rat(1,2),_rat(1,2)], [_rat(1),_rat(0)]]
    elif name == "single-item":
        valid = r["value"] == _rat(3) and r["actions"] == ["take"]
    elif name == "facility":
        valid = r["cost"] == _rat(10) and r["lower_bound"] == "open"
    else:
        raise ValueError("unspecified scope")
    _expect(valid, name+"/result")
    return dict(formal=info["formal"], program=info["program"], gaps=info["gaps"], result=r,
                direct=denial["diagnostic"]["code"], forged=invalid["diagnostic"]["code"])


def check(root, bundle):
    from .replay import TASKS
    commands, models = [], {}
    with TemporaryDirectory() as tmp:
        for i, name in enumerate(TASKS):
            alias = Path(tmp)/f"case-{i}.json"
            alias.write_bytes((root/"examples/tasks"/(name+".json")).read_bytes())
            commands.append(["compile", str(alias)])
        for name in SCOPES:
            src = "examples/scopes/"+name
            task = src+".json"
            candidate = src+"-candidate.json"
            models[name] = json.loads((root/task).read_bytes())["model"]
            bad = Path(tmp)/(name+".json")
            original = json.loads((root/candidate).read_bytes())
            bad.write_text(json.dumps(dict(original, proved=True)), encoding="utf8")
            commands.extend([["inspect",task,"--candidate",candidate], ["compile",task],
                             ["inspect",task,"--candidate",str(bad)]])
        results = _run(root, commands)
    aliases = {}
    for name, (exitcode, actual) in zip(TASKS, results):
        canonical = json.dumps(actual, sort_keys=True).encode()
        _expect(exitcode == 0 and canonical == json.dumps(bundle[name+"-index"], sort_keys=True).encode(),
                name+"/renamed task")
        aliases[name] = sha256(canonical).hexdigest()
    scopes = {}
    for i, name in enumerate(SCOPES):
        pos = len(TASKS)+3*i
        scopes[name] = check_scope(name, models[name], results[pos:pos+3])
    return dict(aliases=aliases, scopes=scopes)


def compatibility(root):
    """Compare actual legacy process exits and JSON, ignoring only the two timing fields."""
    fixtures = json.loads((root/"tests/compat/v04.json").read_bytes())
    rows = []
    for case in fixtures:
        cmd = [sys.executable, "-I", "-B", "-X", "utf8", "-c",
               "import sys,runpy;sys.path.insert(0,'.');runpy.run_path('orproof.py',run_name='__main__')",
               *case["args"]]
        proc = subprocess.run(cmd, cwd=root/"legacy", capture_output=True, timeout=60)
        data = json.loads(proc.stdout, object_hook=lambda d: {
            k:v for k,v in d.items() if k not in ("elapsed_ms","wall_time_ms")})
        error = re.search(r"\bE_[A-Z0-9_]+\b", data.get("error", ""))
        actual = dict(output=data, exit_code=proc.returncode, error_code=error.group() if error else None)
        canonical = json.dumps(actual, sort_keys=True, allow_nan=False)
        _expect(canonical == json.dumps(case["expected"], sort_keys=True), "legacy/"+str(case["args"]))
        rows.append(dict(args=case["args"], exit_code=proc.returncode, error_code=actual["error_code"],
                         sha256=sha256(canonical.encode()).hexdigest()))
    _expect(len(rows) == 14 and {r["exit_code"] for r in rows} == {0,1}, "legacy inventory")
    return rows


if __name__ == "__main__":
    invoke()
