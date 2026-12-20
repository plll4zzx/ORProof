"""Fixed child entry. Only the host can start Lean or sign a receipt."""
import json
from pathlib import Path
from subprocess import CompletedProcess
import sys


def emit(**msg):
    print(json.dumps(msg, separators=(",", ":")), flush=True)


def run():
    sys.path.insert(0, "/pkg")
    from core.isolation import profile, MAX_FRAME
    profile(initial=False)
    from core.admission import decode, need
    from core.math import identity, load
    from formal import kernel
    from formal.isolated import audit_ref
    from frontends.task import execute, REPORT

    def exchange(op, source=None):
        emit(op=list(op), source=source)
        rc, log = decode(sys.stdin.buffer.readline(MAX_FRAME+1), MAX_FRAME, "protocol")
        return CompletedProcess(op, rc, log)

    kernel.transport.set(exchange)
    report = execute(Path("/data"), load("/ticket/task.json"), load("/ticket/changes.json"),
                     prove=True, cold=sys.argv[1] == "replay")
    proof = report["proof"]
    need(proof["scope"] == "instance_decision" and proof["translation"] == "lean_vector_instance"
         and proof["family"] == "open", "scope")
    emit(op=["result"], digest=identity(REPORT, report), claim=proof["status"],
         audit=audit_ref(proof["module"], proof["axioms"]))


if __name__ == "__main__":
    try:
        run()
    except Exception:
        emit(op=["failure"])
        sys.exit(1)
