"""Host-only stop record for isolated verification. Never mounted into workers."""
import argparse
from contextlib import contextmanager
import json
import os
from pathlib import Path
import re
import stat
import sys
import time

from core.admission import Denied, decode, exact, need

FILE = "verification.json"
SCHEMA = "orproof.guard-state.v1"
REASONS = {"exit", "signal", "timeout", "budget", "transport", "environment"}
STATES = {"running": {"pending"}, "stopped": REASONS, "ready": {"finished", "rejected", "reset"}}
COPIES = "orproof.copies.v1"


class Withdrawn(Denied):
    """An authorization changed during this operation. Never reuse the old grant."""


def directory(path):
    return Path(path) if path is not None else Path.home()/".local/state/orproof"


class LeanFailure(Denied):
    def __init__(self, reason):
        super().__init__(reason if reason in ("timeout", "budget") else "kernel")
        self.reason = reason


@contextmanager
def locked(path):
    need(sys.platform == "linux", "isolation")
    import fcntl
    path = directory(path)
    path.mkdir(mode=0o700, parents=True, exist_ok=True)
    fd = os.open(path, os.O_DIRECTORY | os.O_NOFOLLOW | os.O_RDONLY)
    try:
        info = os.fstat(fd)
        need(info.st_uid == os.geteuid() and info.st_mode & 0o077 == 0, "isolation")
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise Denied("busy") from None
        yield fd
    finally:
        os.close(fd)


def _load(fd, name):
    try:
        stream = os.open(name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=fd)
    except FileNotFoundError:
        return None
    with os.fdopen(stream, "rb") as source:
        info = os.fstat(stream)
        need(stat.S_ISREG(info.st_mode) and info.st_uid == os.geteuid() and
             info.st_mode & 0o077 == 0 and info.st_nlink == 1, "isolation")
        row = decode(source.read(1025), 1024, "isolation")
        need(type(row) is dict, "isolation")
        return row


def read(fd):
    row = _load(fd, FILE)
    if row is None:
        return None
    metrics = ("wall_ms", "child_cpu_ms", "child_maxrss_kib")
    exact(row, ("schema", "state", "reason", "incident", *metrics), "isolation")
    need(row["schema"] == SCHEMA and row["reason"] in STATES.get(row["state"], ()) and
         re.fullmatch("[a-f0-9]{32}", row["incident"]) and
         all(type(row[k]) is int and row[k] >= 0 for k in metrics), "isolation")
    return row


def write(fd, row, name=FILE):
    draft = ".pending-"+os.urandom(16).hex()
    stream = os.open(draft, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600, dir_fd=fd)
    try:
        with os.fdopen(stream, "wb") as output:
            output.write((json.dumps(row, sort_keys=True)+"\n").encode())
            output.flush()
            os.fsync(output.fileno())
        os.replace(draft, name, src_dir_fd=fd, dst_dir_fd=fd)
        os.fsync(fd)
    finally:
        try:
            os.unlink(draft, dir_fd=fd)
        except FileNotFoundError:
            pass


def _erase(parent, name):
    """Remove only a registered scratch tree. Never follow links or cross devices."""
    fd = os.open(name, os.O_RDONLY | os.O_NOFOLLOW | os.O_DIRECTORY, dir_fd=parent)
    try:
        info = os.fstat(fd)
        need(info.st_dev == os.fstat(parent).st_dev and info.st_uid == os.geteuid(), "isolation")
        for leaf in os.listdir(fd):
            item = os.stat(leaf, dir_fd=fd, follow_symlinks=False)
            if stat.S_ISDIR(item.st_mode):
                _erase(fd, leaf)
            else:
                need(stat.S_ISREG(item.st_mode) and item.st_nlink == 1 and
                     item.st_uid == os.geteuid(), "isolation")
                os.unlink(leaf, dir_fd=fd)
        os.fsync(fd)
        need(os.path.samestat(info, os.stat(name, dir_fd=parent, follow_symlinks=False)), "isolation")
        os.rmdir(name, dir_fd=parent)
        os.fsync(parent)
    finally:
        os.close(fd)


def _record(fd, row):
    write(fd, row, "copy-"+row["incident"]+".json")


def _sweep(fd):
    """Only entered under the same exclusive lock as all staging and delivery."""
    rows = {}
    pending = set()
    for name in os.listdir(fd):
        if name.startswith("scratch-"):
            pending.add(name)
        if not name.startswith("copy-"):
            continue
        row = _load(fd, name)
        exact(row, ("schema","incident","case","grant","state","restored","cleared_ns","withdrawn_ns"), "isolation")
        token = row["incident"]
        need(row["schema"] == COPIES and re.fullmatch("[a-f0-9]{32}", token) and
             name == "copy-"+token+".json" and
             all(re.fullmatch("[a-f0-9]{64}",row[k]) for k in ("case","grant")) and
             row["state"] in ("active","cleared","withheld","interrupted") and
             all(type(row[k]) is int and row[k]>=0 for k in ("cleared_ns","withdrawn_ns")) and
             (row["state"]=="active") == (row["cleared_ns"]==0) and
             type(row["restored"]) is int and row["restored"]>=0, "isolation")
        rows["scratch-"+token] = row
    need(pending <= rows.keys(), "isolation")
    # A crash can split a multi-result withdrawal after the first durable
    # denial. Propagate that denial again before accepting any new request.
    denied = {r["grant"]:r["withdrawn_ns"] for r in rows.values() if r["withdrawn_ns"]}
    for name,row in rows.items():
        stale = row["state"] == "active"
        revoked = row["grant"] in denied and not row["withdrawn_ns"]
        if revoked:
            row["withdrawn_ns"] = denied[row["grant"]]
        if name in pending:
            _erase(fd, name)
            if not stale:
                row["restored"] += 1
        if stale or name in pending:
            if stale:
                row["state"] = "interrupted"
            row["cleared_ns"] = time.time_ns()
        if stale or name in pending or revoked:
            _record(fd, row)
    return list(rows.values())


def _withdraw(fd, rows, grant):
    affected = []
    stamp = time.time_ns()
    for row in rows:
        if row["grant"] == grant:
            if not row["withdrawn_ns"]:
                row["withdrawn_ns"] = stamp
                _record(fd, row)
            affected.append(row["case"])
    return sorted(set(affected))


def withdraw(path, case):
    """Revoke a previously issued case and every outcome using its grant."""
    with locked(path) as fd:
        rows = _sweep(fd)
        grants = {r["grant"] for r in rows if r["case"] == case}
        need(len(grants)==1, "case")
        return dict(state="withdrawn", cases=_withdraw(fd,rows,grants.pop()))


@contextmanager
def _workspace(fd, path, rows, incident, scope):
    if scope is None:
        yield None
        return
    case,grant = scope
    need(all(re.fullmatch("[a-f0-9]{64}",s) for s in scope), "isolation")
    need(not any(r["grant"]==grant and r["withdrawn_ns"] for r in rows), "policy")
    need(all(r["incident"]!=incident for r in rows), "isolation")
    name = "scratch-"+incident
    row = dict(schema=COPIES, incident=incident, case=case, grant=grant, state="active",
               restored=0, cleared_ns=0, withdrawn_ns=0)
    _record(fd, row)
    os.mkdir(name, mode=0o700, dir_fd=fd)
    try:
        need(os.path.samestat(os.fstat(fd),directory(path).stat()), "isolation")
        yield directory(path)/name
    except Withdrawn:
        # Write the denial before erasing. A lost process cannot undo a withdrawal.
        _withdraw(fd,[row,*rows],grant)
        row["state"] = "withheld"
        raise
    except BaseException:
        row["state"] = "withheld"
        raise
    else:
        row["state"] = "cleared"
    finally:
        _erase(fd,name)
        if row["state"] == "active":
            row["state"] = "interrupted"
        row["cleared_ns"] = time.time_ns()
        _record(fd,row)


@contextmanager
def supervise(path=None, *, scope=None, final_check=None):
    """Serialize requests. A killed host leaves a durable running record, never a retry."""
    with locked(path) as fd:
        import resource
        copies = _sweep(fd)
        last = read(fd)
        need(last is None or last["state"] == "ready", "stopped")
        row = dict(schema=SCHEMA, state="running", reason="pending", incident=os.urandom(16).hex(),
                   wall_ms=0, child_cpu_ms=0, child_maxrss_kib=0)
        write(fd, row)
        start = time.monotonic()
        prior = resource.getrusage(resource.RUSAGE_CHILDREN)
        try:
            with _workspace(fd,path,copies,row["incident"],scope) as workspace:
                yield workspace
            # Keep the grant check and any resulting denial in the same critical
            # section as the cleanup. Never race another admission to reacquire it.
            if scope is not None and final_check is not None:
                try:
                    final_check()
                except Withdrawn:
                    _withdraw(fd, _sweep(fd), scope[1])
                    raise
        except LeanFailure as exc:
            row.update(state="stopped", reason=exc.reason if exc.reason in REASONS else "transport")
            raise
        except Denied as exc:
            if exc.args == ("timeout",):
                row.update(state="stopped", reason="timeout")
            elif exc.args == ("isolation",):
                row.update(state="stopped", reason="environment")
            else:
                row.update(state="ready", reason="rejected")
            raise
        except BaseException:
            row.update(state="stopped", reason="transport")
            raise
        else:
            row.update(state="ready", reason="finished")
        finally:
            usage = resource.getrusage(resource.RUSAGE_CHILDREN)
            cpu = usage.ru_utime-prior.ru_utime + usage.ru_stime-prior.ru_stime
            row.update(wall_ms=int((time.monotonic()-start)*1000),
                       child_cpu_ms=max(0, int(cpu*1000)), child_maxrss_kib=usage.ru_maxrss)
            write(fd, row)


def inspect(path, *, reset=None):
    with locked(path) as fd:
        _sweep(fd)
        row = read(fd)
        if reset is not None:
            need(row and row["state"] in ("running", "stopped") and reset == row["incident"], "stopped")
            row.update(state="ready", reason="reset")
            write(fd, row)
        return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--state-dir", type=Path)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--reset", metavar="INCIDENT", help="acknowledge a reviewed, inactive incident")
    action.add_argument("--withdraw", metavar="CASE_REF", help="withdraw previously issued local results")
    args = parser.parse_args()
    try:
        result = (withdraw(args.state_dir,args.withdraw) if args.withdraw is not None
                  else inspect(args.state_dir, reset=args.reset))
        print(json.dumps(result, sort_keys=True))
    except Exception:
        print(json.dumps({"status":"unavailable"}))
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
