"""Observe Python audit events around rejected requests. Not an OS sandbox."""
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import process_time_ns


def observe():
    sys.path.insert(0, str(Path.cwd()))
    from frontends.task import main
    active = None

    def audit(event, args):
        if active is None:
            return
        if event == "open" and args[2] & (os.O_WRONLY | os.O_RDWR | os.O_CREAT | os.O_TRUNC):
            active["writes"] += 1
        if event in ("os.remove","os.rename","os.mkdir","os.rmdir","os.link","os.symlink","os.truncate"):
            active["writes"] += 1
        if event in ("subprocess.Popen","os.system","socket.connect","socket.sendto","os.spawn","os.exec"):
            active["external_calls"] += 1

    sys.addaudithook(audit)
    observations = {}
    for name, argv in json.load(sys.stdin).items():
        out = StringIO()
        counts = dict(writes=0, external_calls=0)
        start = process_time_ns()
        with redirect_stdout(out):
            active = counts
            code = main(argv)
            active = None
        elapsed = process_time_ns()-start
        result = json.loads(out.getvalue())
        diag = result.get("diagnostic", {})
        observations[name] = dict(exit=code, status=result["status"], code=diag.get("code"),
                                  path=diag.get("path"), cpu_ns=elapsed, **counts)
    print(json.dumps(observations))


def run(root, bundle):
    task = "examples/tasks/schedule.json"
    change, = bundle["schedule"]["changes"]
    edit, = change["edits"]
    report = bundle["schedule"]
    pin = bundle["schedule-run"]["digest"]
    with TemporaryDirectory(prefix="m1-probes-") as tmp:
        destination = Path(tmp)/"should-not-exist.json"
        requests, expected, pins = {}, {}, {}

        def check(name, data, args, code, path):
            raw = json.dumps(data, sort_keys=True).encode()
            file = Path(tmp)/(name+".json")
            file.write_bytes(raw)
            requests[name] = [str(file) if x is None else x for x in args]
            pins[name] = sha256(raw).hexdigest()
            expected[name] = (code, path)

        run_args = ["run", task, "--report", str(destination), "--changes", None]
        check("unauthorized", [dict(change, edits=[dict(edit, node="contract")])],
              run_args, "E_PERMISSION", "/patch/edits/0/node")
        check("stale", [change, change], run_args, "E_STALE", "/change/base")
        check("wrong_task", [dict(change, task=bundle["pack-run"]["task"])],
              run_args, "E_SCOPE", "/change/task")
        replay = ["--report", None, "--expect", pin]
        check("replaced", dict(report, proof=None), ["replay", task, *replay], "E_EVIDENCE", "/report")
        check("wrong_contract", report, ["replay", "examples/tasks/schedule-longest.json", *replay],
              "E_EVIDENCE", "/compiled/task_ref")
        check("over_budget", [change]*33, run_args, "E_BUDGET", "/changes")
        manifest = json.loads((root/"examples/tasks/pack.json").read_bytes())
        original = json.loads((root/manifest["imports"]["problem"]["path"]).read_bytes())
        previous = Path(tmp)/"previous.json"
        previous.write_text(json.dumps(bundle["pack"]), encoding="utf8")
        # Resolve unchanged imports in the copied tree. Retain every module path, including
        # the model path, so refusal cannot be attributed merely to a different filename.
        for name, revision in (("omitted_capacity", dict(original, constraints=[])),
                               ("reversed_direction", dict(original, direction="minimize"))):
            sub = Path(tmp)/name
            for ref in manifest["imports"].values():
                target = sub/ref["path"]
                target.parent.mkdir(exist_ok=True, parents=True)
                target.write_bytes((root/ref["path"]).read_bytes())
            raw = json.dumps(revision).encode()
            model = manifest["imports"]["problem"]
            (sub/model["path"]).write_bytes(raw)
            model["sha256"] = sha256(raw).hexdigest()
            check(name, manifest, ["replay", None, "--root", str(sub), "--report", str(previous),
                                   "--expect", bundle["pack-run"]["digest"]], "E_EVIDENCE", "/compiled/task_ref")
        p = subprocess.run([sys.executable, "-I", "-B", "-X", "utf8", str(Path(__file__).resolve())],
                           cwd=root, input=json.dumps(requests).encode(), capture_output=True,
                           timeout=90, check=True)
        results = json.loads(p.stdout)
        if set(results) != set(expected) or destination.exists():
            raise ValueError("incomplete probes or unexpected report")
        for name, (code, path) in expected.items():
            row = results[name]
            if (row["exit"], row["status"], row["code"], row["path"], row["writes"],
                    row["external_calls"]) != (1, "rejected", code, path, 0, 0):
                raise ValueError("rejection probe failed "+name+" "+str(row))
            row.update(input_sha256=pins[name], expected_code=code, expected_path=path)
        return results


if __name__ == "__main__":
    observe()
