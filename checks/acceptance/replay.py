"""Run the frozen task CLI in fresh processes. Never load a proof into this process."""
import json
from pathlib import Path
import subprocess
import sys

TASKS = ("schedule", "pack", "schedule-longest", "pack-swapped", "periods-ab", "periods-bc")


def collect(candidate, output):
    output = output.resolve()
    output.mkdir(parents=True, exist_ok=False)

    def invoke(key, *args):
        cmd = [sys.executable, "-I", "-B", "-X", "utf8", "-c",
               "import sys;sys.path.insert(0,'.');from frontends.task import main;sys.exit(main())", *args]
        p = subprocess.run(cmd, cwd=candidate, capture_output=True, timeout=1200)
        (output/(key+".json")).write_bytes(p.stdout)
        if p.returncode:
            raise RuntimeError((key, p.returncode, p.stdout[-200:], p.stderr[-200:]))
        return json.loads(p.stdout)

    for name in TASKS:
        task = "examples/tasks/"+name+".json"
        extra = ["--changes", "examples/tasks/"+name+"-changes.json"] if name in TASKS[:2] else []
        invoke(name+"-index", "compile", task)
        report = str(output/(name+".json"))
        recorded = invoke(name+"-run", "run", task, *extra, "--prove", "--report", report)
        cold = invoke(name+"-replay", "replay", task, "--prove", "--report", report,
                      "--expect", recorded["digest"])
        if cold["digest"] != recorded["digest"] or cold["status"] != "replayed":
            raise RuntimeError(name+" cold replay mismatch")
        print(name, cold["proof"]["status"], cold["digest"], file=sys.stderr, flush=True)
    invoke("transfer", "transfer", "examples/tasks/pack.json", "--target",
           "examples/tasks/pack-swapped.json", "--map", "examples/tasks/columns.json")


if __name__ == "__main__":
    collect(Path(sys.argv[1]), Path(sys.argv[2]))
