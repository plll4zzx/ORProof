"""Investigate the B01 guarantee through JSON Lines, including a host restart."""
from contextlib import contextmanager
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]


def sample(path):
    return json.loads((ROOT/"examples"/path).read_text(encoding="utf8"))


@contextmanager
def session(state):
    command = [sys.executable, "-B", "-m", "frontends.agent", "--state", str(state)]
    with subprocess.Popen(command, cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as proc:
        current = {}

        def send(op, **args):
            if op in ("apply", "resume"):
                args["cursor"] = current["cursor"]
            elif op not in ("inspect", "history", "research_report"):
                args["revision"] = current["head"]
            print(json.dumps(dict(schema="orproof.agent.v1", op=op, **args)), file=proc.stdin, flush=True)
            line = proc.stdout.readline()
            if not line:
                raise RuntimeError("host stopped")
            reply = json.loads(line)
            if reply["status"] != "ok":
                raise RuntimeError(reply.get("result", reply)["diagnostic"]["code"])
            current.update(head=reply["head"], cursor=reply["cursor"])
            return reply["result"]

        try:
            yield send
        finally:
            proc.stdin.close()


def investigate(state):
    with session(state) as send:
        initial = send("inspect")
        scan = sample("synthesis/scan.patch.json")
        search = send("synthesize", patches=[scan])
        if search["status"] != "screened":
            return dict(status="open", search=search)
        send("apply", patch=scan)
        base = send("analyze")
        failure = send("concretize", parent=base["ref"], point=sample("analysis/suspect.json"))
        target = initial["manifest"]["task"]["target"]
        proposal = send("derive", target=target, unknown="t")
        archive = dict(status="open", initial=initial, search=search, analysis=base,
                       failure=failure, proposal=proposal)
        if (failure["status"] != "counterexample" or proposal["status"] != "kernel_envelope_checked"
                or not proposal["patch"]):
            return archive
        send("apply", patch=proposal["patch"])
        program = send("inspect")
        passed = [r["revision"]["id"] for r in search["checkpoint"]["records"] if r["status"] == "screened"]
        if program["revision"]["id"] not in passed:
            raise RuntimeError("selected revision was not screened")
        root = send("analyze", limits=dict(modules=0))
        row = dict(name="pair", terms=dict(base=2, q=1, z=-2), constant=0, origin=dict(rule="add"))
        child = send("refine", parent=root["ref"], branch="small", row=row,
                     weights=dict(left=1, right=1, work=1))
        proposal_rows = send("analyze", parent=child["ref"], limits=dict(modules=0))
        cert = proposal_rows["certificate"]
        weights = cert["bounds"]["small"]["multipliers"]
        weights.update(left=0, right=0, work=0, pair=weights["work"])
        paused = send("analyze", parent=child["ref"], certificate=cert, limits=dict(modules=0))
        archive.update(program=program, root=root, refinement=child, paused=paused)
        if not paused["ticket"]:
            return archive
    with session(state) as send:
        history = send("history")
        saved = send("research_report", ref=paused["ref"])
        if saved["pending"] != paused["pending"] or saved["ticket"] != paused["ticket"]:
            raise RuntimeError("continuation changed")
        bound = send("resume", ticket=history["research"][-1]["ticket"])
        archive.update(upper=bound)
        if bound["status"] != "kernel_transfer_checked":
            return archive
        realized = send("concretize", parent=bound["ref"], point=sample("analysis/small.json"))
        archive.update(realized=realized)
        if realized["status"] != "realized":
            return archive
        floor = send("class_lower", inputs=realized["replay"]["certificate"]["inputs"])
        scope = bound["scope"]
        result = send("check_tightness", upper=bound["ref"], lower=floor["ref"],
                      algorithm_class=scope["algorithm_class"], reference=scope["reference"])
        archive.update(lower=floor, result=result, status=result["status"], history=send("history"))
        return archive


def main():
    with TemporaryDirectory() as folder:
        result = investigate(Path(folder)/"research.sqlite")
    print(json.dumps(result, indent=2))
    return int(result["status"] != "kernel_tight_checked")


if __name__ == "__main__":
    sys.exit(main())
