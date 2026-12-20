"""A JSON Lines client. It has no access to the compiler, proof cache or SQLite contents."""
import argparse
from contextlib import contextmanager
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]


class Blocked(Exception):
    pass


@contextmanager
def session(state):
    command = [sys.executable, "-B", "-m", "frontends.agent", "--state", str(state),
               "--problem", "examples/step_capacity.json", "--contract", "examples/contracts/family_optimal.json",
               "--analysis", "examples/analysis/increments.json", "--program", "examples/agent/stalled.orp",
               "--guards", "--data", "examples/agent/capacity.json"]
    with subprocess.Popen(command, cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as proc:
        def send(op, **args):
            print(json.dumps(dict(schema="orproof.agent.v1", op=op, **args)), file=proc.stdin, flush=True)
            line = proc.stdout.readline()
            if not line:
                raise Blocked("E_HOST")
            reply = json.loads(line)
            if reply["status"] != "ok":
                raise Blocked(reply.get("result", reply)["diagnostic"]["code"])
            return reply

        try:
            yield send
        finally:
            proc.stdin.close()


def propose(issue, sites):
    """A candidate restriction, not an inference that this action always fails."""
    if issue["code"] != "E_DECREASE" or issue["status"] != "refuted":
        raise Blocked("E_GOAL")
    for event in reversed(issue["facts"]["choices"]):
        for key in issue["editable"]:
            site = sites[key]
            if (site["kind"] != "guard" or not site["writable"]
                    or site["anchor"] != event["path"]+"/3"):
                continue
            action, bad = site["action"], event["action"]
            exclude = ["or", ["<", action, bad], ["<", bad, action]]
            return dict(op="fill", node=key, expression=["and", site["value"], exclude])
    raise Blocked("E_PERMISSION")


def prepare(send):
    start = send("inspect")
    before = send("check", revision=start["head"])["result"]
    found = next((d for d in before["diagnostics"] if d["code"] == "E_DECREASE"), None)
    if not found:
        raise Blocked("E_GOAL")
    detail = send("explain", revision=start["head"], index=before["index"], goal=found["goal"])
    issue = detail["result"]["diagnostics"][0]
    replay = send("replay", **issue["replay"])["result"]
    if replay["status"] != "replayed" or replay["trace"]["actions"] != issue["witness"]["actions"]:
        raise Blocked("E_EVIDENCE")
    edit = propose(issue, start["result"]["sites"])
    patch = dict(schema="orproof.patch.v1", task=start["task"], base=start["head"], edits=[edit])
    changed = send("apply", cursor=start["cursor"], patch=patch)
    diff = send("compare", base=start["head"], revision=changed["head"])["result"]
    # Exercise rollback and verify the exact same candidate is selected again.
    restored = send("undo", cursor=changed["cursor"], task=start["task"], base=changed["head"])
    if restored["head"] != start["head"] or diff["sites"] != [edit["node"]]:
        raise Blocked("E_REVISION")
    selected = send("apply", cursor=restored["cursor"], patch=patch)
    if selected["head"] != changed["head"]:
        raise Blocked("E_REVISION")
    # Deliberately stop before proof submission, with an incomplete path frontier.
    paused = send("check", revision=selected["head"], mode="audit", limits=dict(paths=1, modules=0))["result"]
    if not paused["pending"] or not paused["ticket"]:
        raise Blocked("E_BUDGET")
    return dict(status="paused", manifest=start["result"]["manifest"], original=start["result"]["source"],
                before=before, replay=replay, patch=patch, comparison=diff,
                restored=restored["head"], paused=paused)


def finish(send, expected=None):
    state = send("history")
    checks = state["result"]["checks"]
    saved = checks[-1]["ticket"] if checks else None
    if not saved or (expected is not None and saved != expected):
        raise Blocked("E_STALE")
    if (saved["workspace"], saved["task"], saved["revision"]) != (state["workspace"], state["task"], state["head"]):
        raise Blocked("E_SCOPE")
    current = send("inspect")["result"]["revision"]
    parent = current["parent"]
    first = checks[-1]
    while first["resumed_from"] is not None:
        first = checks[first["resumed_from"]]
    if not parent or not first["index"] or checks[first["index"]-1]["revision"] != parent:
        raise Blocked("E_REVISION")
    original = send("report", index=first["index"]-1)["result"]
    issue = next((row for row in original["diagnostics"] if row["code"] == "E_DECREASE"), None)
    sites = send("inspect", revision=parent)["result"]["sites"]
    if not issue or current["patch"]["edits"] != [propose(issue, sites)]:
        raise Blocked("E_EVIDENCE")
    after = send("resume", cursor=state["cursor"], ticket=saved)["result"]
    comparison = send("compare", base=parent, revision=state["head"])["result"]
    accepted = (after["status"] == "proved" and not after["pending"]
                and after.get("audit", {}).get("status") == "equal"
                and after["regression"] and all(row["status"] == "instance_checked" for row in after["regression"]))
    return dict(status="verified" if accepted else "open", after=after, comparison=comparison)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--state", type=Path)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--pause", action="store_true")
    group.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    if (args.pause or args.resume) and not args.state:
        parser.error("split runs require --state")
    result = {}
    try:
        with TemporaryDirectory() as tmp:
            path = args.state.resolve() if args.state else Path(tmp)/"session.sqlite"
            if not args.resume:
                with session(path) as send:
                    result = prepare(send)
            if not args.pause:
                with session(path) as send:
                    result.update(finish(send, result.get("paused", {}).get("ticket")))
    except Blocked as exc:
        result.update(status="blocked", code=str(exc))
    print(json.dumps(result, indent=2))
    return int(result["status"] not in ("verified", "paused"))


if __name__ == "__main__":
    sys.exit(main())
