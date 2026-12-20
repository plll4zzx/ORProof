"""Run a paired incremental and cold audit through JSON Lines only."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]


def main():
    command = [sys.executable, "-B", "-m", "frontends.agent",
               "--problem", "examples/step_capacity.json", "--contract", "examples/contracts/family_optimal.json",
               "--analysis", "examples/analysis/increments.json", "--program", "examples/program/increments.orp",
               "--data", "examples/agent/capacity.json"]
    with subprocess.Popen(command, cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as proc:
        def send(op, **args):
            print(json.dumps(dict(schema="orproof.agent.v1", op=op, **args)), file=proc.stdin, flush=True)
            reply = json.loads(proc.stdout.readline())
            if reply["status"] != "ok":
                raise RuntimeError(reply)
            return reply

        start = send("inspect")
        first = send("check", revision=start["head"])["result"]
        site, = start["result"]["sites"]
        patch = dict(schema="orproof.patch.v1", base=start["head"], task=start["task"],
                     edits=[dict(op="fill", node=site, expression=["-", 2, "delta"])])
        child = send("apply", patch=patch, cursor=start["cursor"])
        paired = send("check", revision=child["head"], mode="audit")["result"]
        proc.stdin.close()
    print(json.dumps(dict(initial=first, edited=paired), indent=2))
    return int(proc.returncode != 0 or first["status"] != "proved" or paired["status"] != "proved"
               or paired["audit"]["status"] != "equal")


if __name__ == "__main__":
    sys.exit(main())
