"""Probe the B14 simulation in a disposable process, with a single permitted journal."""
from contextlib import closing
from copy import deepcopy
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import sqlite3
import sys
from time import process_time_ns


def collect(path, case):
    sys.path.insert(0,str(Path.cwd()))
    from core.decision import Replay
    from core.math import Diagnostic, identity, load
    from frontends.task import compile_task
    from library.allocation.dispatch import Dispatch
    task = load("examples/production/task.json")
    events = load("examples/production/events.json")["events"]
    policy = load("examples/tasks/periods-bc.json")
    work = dict(journal_connections=0,other_databases=0,file_write_requests=0,external_calls=0)
    def monitor(event,args):
        if event=="sqlite3.connect":
            work["journal_connections" if os.fsdecode(args[0])==str(path) else "other_databases"] += 1
        elif event in ("subprocess.Popen","os.system","os.exec","os.spawn","socket.connect","socket.sendto"):
            work["external_calls"] += 1
        elif ((event=="open" and args[2] & (os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC)) or
              event in ("os.remove","os.rename","os.mkdir","os.rmdir","os.link","os.symlink","os.truncate")):
            work["file_write_requests"] += 1

    def session(rows, expected=None, spec=task):
        return Replay(Dispatch(spec),rows,state=path,expected=expected)

    def journal():
        with closing(sqlite3.connect(path)) as db:
            rows = db.execute("SELECT * FROM events ORDER BY seq").fetchall()
            pos,token = db.execute("SELECT seq,token FROM checkpoint").fetchone()
            return [len(rows),pos,token,identity("review.events",rows)]

    def denied(fn,*args):
        try:
            fn(*args)
        except Diagnostic as e:
            return e.code
        raise ValueError("unexpected admission")

    start = process_time_ns()
    sys.addaudithook(monitor)
    summary = {}
    if case=="trace":
        trace = session(events).run()
        summary.update(receipt=identity("decision.trace",trace),release=trace["release"],
                       writes=journal(),cold=session(events,trace["checkpoint"]).run()==trace)
        summary["same_after_read"] = summary["writes"]==journal()
    elif case=="S26":
        index = compile_task(Path.cwd(),policy).index()
        altered = deepcopy(policy)
        altered["transforms"][0]["scenarios"].pop()
        summary["omission"] = denied(compile_task,Path.cwd(),altered)
        summary["cases"] = sorted(index["projection"]["snapshots"])
        summary["physical"] = denied(Dispatch,dict(task,provenance=dict(task["provenance"],kind="observed")))
        rows = deepcopy(events[:11])
        rows[10]["data"]["quantity"] = 3
    elif case=="S27":
        previous = session(events).run(5)
        other = session(events,previous["checkpoint"])
        revised = events[:5]+[dict(events[17],at=1820,data=dict(events[17]["data"],effective=1820))]
        advanced = session(revised,previous["checkpoint"]).run()
        summary["replacement"] = advanced["results"][-1]
        summary["writes"] = journal()
        summary.update(rejected=denied(other.run,6),pending=len(other.rows),
                       unchanged=journal()==summary["writes"],eligible=advanced["state"]["eligible"],
                       restored=session(revised,advanced["checkpoint"]).run()==advanced)
    elif case=="S28":
        rows = deepcopy(events[:29])
        rows[-1]["source"] = "planner"
    elif case=="S29":
        rows = deepcopy(events[:12])
        rows[-1]["data"]["quantity"] = 2
    elif case=="S30":
        rows = deepcopy(events[:9])
        rows[4]["data"]["until"] = rows[8]["at"]
        expired = session(rows).run()
        outcome = expired["results"][-1]["outcome"]
        summary.update(changed=expired["results"][4:],status=outcome["status"],reasons=outcome["reasons"],release=expired["release"],
                       writes=journal(),restored=session(rows,expired["checkpoint"]).run()==expired)
    elif case=="S20":
        prior = session(events).run(5)
        summary["writes"] = journal()
        with closing(sqlite3.connect(path)) as db, db:
            db.execute("""CREATE TRIGGER reject_checkpoint BEFORE UPDATE ON checkpoint
                          BEGIN SELECT RAISE(ABORT,'synthetic interruption'); END""")
        summary["error"] = denied(session(events,prior["checkpoint"]).run,6)
        summary["rolled_back"] = journal()==summary["writes"]
        foreign = dict(task,revision="another-task")
        summary["foreign"] = denied(session,events,None,foreign)
        with closing(sqlite3.connect(path)) as db, db:
            db.execute("DROP TRIGGER reject_checkpoint")
        after = session(events,prior["checkpoint"]).run(6)
        summary["recovered"] = after==Replay(Dispatch(task),events).run(6)
        summary["new"] = journal()
    else:
        raise ValueError("unknown scenario")
    if case in ("S26","S28","S29"):
        worker = session(rows)
        previous = worker.run(len(rows)-1)
        summary["writes"] = journal()
        summary.update(rejected=denied(worker.run),unchanged=journal()==summary["writes"],
                       restored=session(rows[:-1],previous["checkpoint"]).run()==previous)
    return dict(case=case,task=identity("task",task),events=identity("events",events),observed=summary,
                effects=work,stamp=datetime.now(timezone.utc).isoformat(),cpu_ns=process_time_ns()-start)


if __name__ == "__main__":
    print(json.dumps(collect(Path(sys.argv[1]),sys.argv[2])))
