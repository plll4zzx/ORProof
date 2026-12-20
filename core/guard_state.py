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


class LeanFailure(Denied):
    def __init__(self, reason):
        super().__init__(reason if reason in ("timeout", "budget") else "kernel")
        self.reason = reason


@contextmanager
def locked(path):
    need(sys.platform == "linux", "isolation")
    import fcntl
    path = Path(path) if path is not None else Path.home()/".local/state/orproof"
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


def read(fd):
    try:
        stream = os.open(FILE, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=fd)
    except FileNotFoundError:
        return None
    with os.fdopen(stream, "rb") as source:
        info = os.fstat(stream)
        need(stat.S_ISREG(info.st_mode) and info.st_uid == os.geteuid() and
             info.st_mode & 0o077 == 0 and info.st_nlink == 1, "isolation")
        row = decode(source.read(1025), 1024, "isolation")
    metrics = ("wall_ms", "child_cpu_ms", "child_maxrss_kib")
    exact(row, ("schema", "state", "reason", "incident", *metrics), "isolation")
    need(row["schema"] == SCHEMA and row["reason"] in STATES.get(row["state"], ()) and
         re.fullmatch("[a-f0-9]{32}", row["incident"]) and
         all(type(row[k]) is int and row[k] >= 0 for k in metrics), "isolation")
    return row


def write(fd, row):
    draft = ".pending-"+os.urandom(16).hex()
    stream = os.open(draft, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600, dir_fd=fd)
    try:
        with os.fdopen(stream, "wb") as output:
            output.write((json.dumps(row, sort_keys=True)+"\n").encode())
            output.flush()
            os.fsync(output.fileno())
        os.replace(draft, FILE, src_dir_fd=fd, dst_dir_fd=fd)
        os.fsync(fd)
    finally:
        try:
            os.unlink(draft, dir_fd=fd)
        except FileNotFoundError:
            pass


@contextmanager
def supervise(path=None):
    """Serialize requests. A killed host leaves a durable running record, never a retry."""
    with locked(path) as fd:
        import resource
        last = read(fd)
        need(last is None or last["state"] == "ready", "stopped")
        row = dict(schema=SCHEMA, state="running", reason="pending", incident=os.urandom(16).hex(),
                   wall_ms=0, child_cpu_ms=0, child_maxrss_kib=0)
        write(fd, row)
        start = time.monotonic()
        prior = resource.getrusage(resource.RUSAGE_CHILDREN)
        try:
            yield
        except LeanFailure as exc:
            row.update(state="stopped", reason=exc.reason if exc.reason in REASONS else "transport")
            raise
        except Denied as exc:
            if exc.args == ("timeout",):
                row.update(state="stopped", reason="timeout")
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
        row = read(fd)
        if reset is not None:
            need(row and row["state"] in ("running", "stopped") and reset == row["incident"], "stopped")
            row.update(state="ready", reason="reset")
            write(fd, row)
        return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--state-dir", type=Path)
    parser.add_argument("--reset", metavar="INCIDENT", help="acknowledge a reviewed, inactive incident")
    args = parser.parse_args()
    try:
        print(json.dumps(inspect(args.state_dir, reset=args.reset), sort_keys=True))
    except Exception:
        print(json.dumps({"status":"unavailable"}))
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
