"""A JSON Lines client exercising a failed edit, repair, cold check and rollback."""
import argparse
from contextlib import contextmanager
import json
from pathlib import Path
from subprocess import PIPE, Popen
import sys

SCHEMA = "orproof.agent.v1"


@contextmanager
def connect(args):
    with Popen([sys.executable, "-B", "-m", "frontends.branch_agent", *args],
               stdin=PIPE, stdout=PIPE, text=True, encoding="utf8") as process:
        def send(op, previous=None, **kwargs):
            if previous is not None:
                kwargs.update(task=previous["task"], cursor=previous["cursor"], base=previous["head"])
            print(json.dumps(dict(schema=SCHEMA, op=op, **kwargs)), file=process.stdin, flush=True)
            line = process.stdout.readline()
            if not line:
                raise RuntimeError("no reply from branch host")
            reply = json.loads(line)
            if "head" not in reply:
                raise RuntimeError(reply)
            return reply
        try:
            yield send
        finally:
            process.stdin.close()


def check_repair(start, leaf, diagnostic, weights):
    # Public diagnostics disclose types, never a model-dependent dimension.
    if (diagnostic.get("code"), diagnostic.get("path")) != ("E_CORRESPONDENCE", "/patch/weights"):
        raise RuntimeError("unexpected rejection of weight edit")
    path = leaf["path"]
    if not path or path[-1] not in "LR":
        raise RuntimeError("expected a child of a known split")
    side = "left" if path[-1] == "L" else "right"
    actions = start["result"]["request"]["actions"]
    matches = [(i, a) for i, a in enumerate(actions) if a["path"] == path[:-1]]
    if len(matches) != 1 or leaf["source"] != f"/request/actions/{matches[0][0]}/{side}":
        raise RuntimeError("inconsistent leaf source")
    seed = matches[0][1][side]
    if type(seed) is not list or type(weights) is not list or len(seed) != len(weights):
        raise RuntimeError("wrong repair dimension")


def run(send, weights):
    start = send("inspect")
    leaf, = [g for g in start["obligations"] if any(
        a["kind"] == "weights" and "provided" in a["methods"] for a in g["allowed"])]
    patch = dict(kind="weights", method="provided", path=leaf["path"], weights=[])
    failed = send("apply", start, patch=patch)
    if failed["status"] != "rejected" or failed["head"] != start["head"]:
        raise RuntimeError("bad dimensions must preserve the current proof")
    check_repair(start, leaf, failed["result"]["diagnostic"], weights)
    repaired = send("apply", failed, patch=dict(patch, weights=weights))
    if repaired["status"] != "ok" or repaired["bound"] == start["bound"]:
        raise RuntimeError("expected a stronger checked bound")
    checked = send("check", repaired)
    if checked["status"] != "ok" or not checked["result"]["proof"]["cold_match"]:
        raise RuntimeError("cold verification failed")
    undone = send("undo", checked)
    if undone["status"] != "ok" or undone["head"] != start["head"] or undone["remaining"] != checked["remaining"]:
        raise RuntimeError("undo lost the original proof or refunded an attempt")
    return start, failed, repaired, checked, undone


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--p0033", type=Path, required=True)
    parser.add_argument("--state", type=Path, required=True)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]/"miplib"
    options = ["--p0033", args.p0033, "--state", args.state, "--proposal", root/"p0033-map.json",
               "--policy", root/"p0033-policy.json"]
    # Supply a previously observed candidate, without trusting its old proof.
    first = (root/"p0033-review.jsonl").read_text(encoding="utf8").splitlines()[0]
    weights = json.loads(first)["request"]["actions"][0]["right"]
    with connect(options) as send:
        steps = run(send, weights)
    with connect([*options, "--expect-state", steps[-1]["checkpoint"]]) as send:
        restored = send("inspect")
        for key in ("checkpoint", "head", "remaining", "obligations", "task"):
            if restored[key] != steps[-1][key]:
                raise RuntimeError("changed after recovery: "+key)
    for name, reply in zip(("inspect", "failure", "repair", "check", "undo", "restart"), (*steps, restored)):
        print(json.dumps(dict(step=name, status=reply["status"], bound=reply["bound"], met=reply["met"],
                              remaining=reply["remaining"], checkpoint=reply["checkpoint"],
                              proof=reply["result"].get("proof"), diagnostic=reply["result"].get("diagnostic"))))


if __name__ == "__main__":
    main()
