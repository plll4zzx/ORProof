"""Child process entry. All adapters share a serial budget and one evidence ledger."""
import sys
from core.backends.isolated import child


def execute(request, now, checkpoint):
    from core.math import Diagnostic
    from .portfolio import Allocation, original, snapshot, validate

    budget = validate(request)
    phases = dict(startup_and_transfer_ns=now(), attempts=[])
    then = now()
    s = snapshot(request["data"], request["case"])
    phases["conversion_ns"] = now()-then
    then = now()
    root = original(s)
    trial = Allocation(request, s, root)
    phases["model_ns"] = now()-then

    def emit():
        checkpoint(dict(report=trial.summarize(), timing=phases))

    emit()
    for name in trial.queue:
        if trial.ledger.stop:
            break
        if now() >= budget.submit:
            trial.ledger.interrupt("timeout", now())
            break
        row = dict(source=name, start_ns=now())
        phases["attempts"].append(row)
        emit()
        try:
            start = now()
            rechecked = trial.refresh()
            row["recheck_ns"] = now()-start
            if "trial_tag" in request:
                row["replayed_events"] = rechecked
            start = now()
            trial.prepare(name)
            row["build_ns"] = now()-start
            if "trial_tag" in request:
                row["network_built"] = trial.network is not None
                row["matched_method"] = trial.obligations.get("method")
            if now() >= budget.submit:
                trial.ledger.interrupt("timeout", now())
                row["status"] = "timeout"
                break
            start = now()
            payload = trial.produce(name)
            row["solve_ns"] = now()-start
            arrival = now()
            trial.ledger.receive(name, trial.ledger.scope, payload, arrival, now)
            event = trial.ledger.events[-1]
            row.update(status=event["status"], recovery_and_verify_ns=event["finished_ns"]-arrival)
        except Diagnostic as exc:
            row.update(status="failed", diagnostic=exc.record())
        row["end_ns"] = now()
        emit()
    if not trial.ledger.stop:
        trial.ledger.interrupt("timeout" if now() >= budget.end else "exhausted", now())
    emit()


if __name__ == "__main__":
    sys.exit(child(execute))
