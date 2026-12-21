"""Exercise the Agent and its SQLite journal on synthetic data. Never export a raw request."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import sqlite3
import subprocess
import sys
from tempfile import TemporaryDirectory
from threading import Barrier
from time import process_time_ns


def require(test, where):
    if not test:
        raise ValueError("agent observation mismatch at "+where)


def message(op, **fields):
    return dict(schema="orproof.agent.v1", op=op, **fields)


class Effects:
    """Observe the approved SQLite path plus the reviewer's read-only connection."""
    def __init__(self, state):
        self.allowed = (str(state), state.as_uri()+"?mode=ro")
        self.counts = dict(external_calls=0, file_write_requests=0, other_databases=0, journal_connections=0)

    def __call__(self, event, args):
        if event in ("subprocess.Popen","os.system","os.exec","os.spawn","socket.connect","socket.sendto"):
            self.counts["external_calls"] += 1
        elif event == "sqlite3.connect":
            name = os.fsdecode(args[0])
            self.counts["journal_connections" if name in self.allowed else "other_databases"] += 1
        elif event == "open" and args[2] & (os.O_WRONLY | os.O_RDWR | os.O_CREAT | os.O_TRUNC):
            self.counts["file_write_requests"] += 1
        elif event in ("os.remove","os.rename","os.mkdir","os.rmdir","os.link","os.symlink","os.truncate"):
            self.counts["file_write_requests"] += 1


def check(state):
    sys.path.insert(0, str(Path.cwd()))
    from core.agent import Workspace
    from core.math import load
    from frontends.analysis import inputs
    from library.schedule_search import schedule_space
    ex = Path("examples")
    task, _ = inputs(ex/"two_machines.json", ex/"analysis/b01.json", ex/"analysis/offline.json",
                     [ex/"analysis/bad_order.json"])
    space = schedule_space(task, load(ex/"program/greedy.json"))
    foreign_task, _ = inputs(ex/"two_machines.json",ex/"tasks/longest.json",ex/"analysis/offline.json",
                             [ex/"analysis/bad_order.json"])
    foreign_space = schedule_space(foreign_task, load(ex/"program/greedy.json"))

    def host():
        return Workspace(space, writable=["preference"], submissions=2, revisions=4, state=state)

    def events():
        with closing(sqlite3.connect(state.as_uri()+"?mode=ro", uri=True)) as db:
            return [(n,json.loads(c)["op"],h) for n,c,h in db.execute(
                "SELECT seq,command,head FROM events ORDER BY seq")]

    def submit(current, value):
        patch = dict(schema="orproof.patch.v1", task=current["task"], base=current["head"],
                     edits=[dict(node="preference",op="fill",expression=value)])
        return message("apply", cursor=current["cursor"], patch=patch)

    def rejection(result, code, current):
        require(result["status"] == "rejected" and result["result"]["diagnostic"]["code"] == code,
                "diagnostic/"+code)
        require(all(result[k] == current[k] for k in ("head","cursor","remaining")), "partial update")
        rejected_codes.append(result["result"]["diagnostic"]["code"])

    rejected_codes = []
    monitor = Effects(state)
    start = process_time_ns()
    sys.addaudithook(monitor)
    w, stale = host(), host()
    seed = w.handle(message("inspect"))
    peer = stale.handle(message("inspect"))
    isolated = Workspace(foreign_space, writable=["preference"])
    outside = isolated.handle(message("inspect"))
    require(outside["task"] != seed["task"] and outside["head"] != seed["head"], "foreign workspace")
    require(seed["result"]["manifest"]["writable"] == ["preference"] and
            seed["result"]["sites"]["preference"]["writable"] and
            not seed["result"]["sites"]["helpers"]["writable"], "authorized slots")
    initial_db = state.read_bytes()
    marker = "ORPROOF_SYNTHETIC_DATA_497185"
    denial = w.handle(message("inspect", private_note=marker))
    rejection(denial,"E_UNKNOWN",seed)
    issue = denial["result"]["diagnostic"]
    history = w.handle(message("history"))
    detail = w.handle(message("explain", revision=seed["head"], goal=issue["goal"]))
    require(history["result"]["rejected"] == 1 and detail["status"] == "ok", "retained diagnostic")
    leaks = {k:marker in json.dumps(r) for k,r in
             (("diagnostic",denial),("history",history),("explain",detail))}
    leaks["journal"] = marker.encode() in state.read_bytes()
    wrong = submit(seed,0)
    wrong["patch"]["edits"].append(dict(node="contract",op="fill",body=[]))
    rejection(w.handle(wrong),"E_PERMISSION",seed)
    foreign = submit(seed,0)
    foreign["patch"]["task"] = outside["task"]
    rejection(w.handle(foreign),"E_SCOPE",seed)
    rejection(w.handle(submit(seed,["at","plan",0])),"E_PERMISSION",seed)
    rejection(w.handle(message("inspect",revision=outside["head"])),"E_REVISION",seed)
    rejection(w.handle(message("undo",cursor=seed["cursor"],task=outside["task"],base=seed["head"])),"E_SCOPE",seed)
    require(isolated.handle(message("inspect")) == outside, "foreign workspace was modified")
    require(initial_db == state.read_bytes(), "journal changed on rejection")
    require(not events() and seed == w.handle(message("inspect")), "atomic rejection")

    barrier = Barrier(2)
    def race(value):
        barrier.wait(timeout=10)
        return w.handle(submit(seed,value))
    with ThreadPoolExecutor(max_workers=2) as pool:
        outcomes = list(pool.map(race,[0,1]))
    child, = [v for v in outcomes if v["status"]=="ok"]
    rejected, = [v for v in outcomes if v["status"]=="rejected"]
    rejection(rejected, "E_STALE", child)
    rejection(stale.handle(submit(peer,1)), "E_STALE", peer)
    require(events() == [(1,"apply",child["head"])] and child["remaining"]["submissions"] == 1,
            "concurrent writers")
    restored = w.handle(message("undo",task=child["task"],cursor=child["cursor"],base=child["head"]))
    require(restored["status"] == "ok" and restored["head"] == seed["head"]
            and restored["cursor"] != seed["cursor"] and restored["remaining"] == child["remaining"], "undo")
    rejection(w.handle(submit(seed,0)), "E_STALE", restored)
    resumed = host()
    current = resumed.handle(message("inspect"))
    history = resumed.handle(message("history"))["result"]["moves"]
    require(history == [dict(op="apply",base=seed["head"],revision=child["head"]),
                        dict(op="undo",base=child["head"],revision=seed["head"])], "replayed undo history")
    require(current["head"] == restored["head"] and current["remaining"] == restored["remaining"]
            and current["cursor"] != restored["cursor"], "recovery")
    rejection(resumed.handle(submit(restored,1)), "E_STALE", current)
    final = resumed.handle(submit(current,0))
    require(final["status"] == "ok" and final["remaining"]["submissions"] == 0, "charge")
    rejection(resumed.handle(submit(final,1)), "E_BUDGET", final)
    require(events() == [(1,"apply",child["head"]),(2,"undo",seed["head"]),(3,"apply",final["head"])],
            "journal after recovery")
    fees = [s["remaining"]["submissions"] for s in (seed,child,restored,current,final)]
    require(fees == [2,1,1,1,0], "charge after restart")
    final_host = host()
    last = final_host.handle(message("inspect"))
    require(last["head"] == final["head"] and last["remaining"] == final["remaining"], "final recovery")
    rejection(final_host.handle(submit(last,1)), "E_BUDGET", last)
    require(len(events()) == 3, "refused write committed")
    return dict(workspace=seed["workspace"], task=seed["task"], snapshot=seed["head"],
                foreign_task=outside["task"], foreign_revision=outside["head"],
                marker_sha256=sha256(marker.encode()).hexdigest(), leaks=leaks,
                timestamp=datetime.now(timezone.utc).isoformat(), cpu_ns=process_time_ns()-start,
                committed_events=[op for _,op,_ in events()], remaining_submissions=fees,
                rejected_codes=rejected_codes, allowed=seed["result"]["manifest"]["writable"],
                effects=dict(monitor.counts), competing_commits=sum(x["status"]=="ok" for x in outcomes),
                recovered=last["head"] == final["head"])


def run(root):
    with TemporaryDirectory(prefix="m1-agent-") as tmp:
        command = [sys.executable, "-I", "-B", "-X", "utf8", str(Path(__file__).resolve()),
                   str(Path(tmp)/"agent.sqlite")]
        proc = subprocess.run(command, cwd=root, capture_output=True, timeout=90)
        if proc.returncode:
            raise ValueError("agent probe failed: "+proc.stderr.decode("utf8","replace").splitlines()[-1][:180])
        return json.loads(proc.stdout)


if __name__ == "__main__":
    print(json.dumps(check(Path(sys.argv[1]))))
