"""Observe the registered B14 trace in the frozen candidate, without modifying it."""
from copy import deepcopy
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory


def observe():
    from core.decision import Replay
    from core.math import Diagnostic
    from frontends.dispatch import run
    from library.allocation.dispatch import Dispatch

    base = Path("examples/production")
    task, stream = [json.loads((base/name).read_bytes()) for name in ("task.json", "events.json")]
    events = stream["events"]

    def replay(rows, **options):
        return Replay(Dispatch(task), rows, **options).run()

    def refuse(rows, **options):
        try:
            replay(rows, **options)
        except Diagnostic as e:
            return e.code
        raise ValueError("unexpected acceptance")

    proof = run(task, stream)
    direct = {k:v for k,v in proof.items() if k not in ("proof","id")}
    with TemporaryDirectory() as folder:
        db = Path(folder)/"events.sqlite"
        cut = Replay(Dispatch(task),events,state=db).run(17)["checkpoint"]
        recovered = replay(events,state=db,expected=cut)
        stale = refuse(events,state=db,expected=cut)
        altered = deepcopy(events)
        altered[4]["data"]["until"] -= 1
        wrong = refuse(altered,state=db)
    duplicate = deepcopy(events[:12])
    duplicate[-1]["data"]["quantity"] += 1
    grant = deepcopy(events[:6])
    grant[4]["source"] = "planner"
    forged = deepcopy(events[:30])
    forged[28]["data"]["digest"] = "0"*64
    outcomes = replay(forged)["results"]
    return dict(task=task, stream=stream, report=proof, prefix=cut, restart=recovered==direct,
                rejected=[stale,wrong,refuse(duplicate),refuse(grant)],
                forged=[outcomes[n]["outcome"]["reasons"] for n in (28,29)])


if __name__ == "__main__":
    sys.path.insert(0,str(Path.cwd()))
    print(json.dumps(observe()))
