"""Local trusted host. Debit the complete invocation before releasing work to a search."""
import argparse
from contextlib import contextmanager
import json
import os
from pathlib import Path
import re
import secrets
import sqlite3
import subprocess
import sys
import time
import tempfile

from checks import freeze
from core.math import Diagnostic, fields, identity
from core.revision import require
from core.verified_journal import VerifiedJournal, checkpoint
from core.wire import MODULE
from frontends import research_session, research_transfer

SCHEMA = "orproof.research-host.v1"


def check(ok, code, expected, actual=None):
    require(ok, code, "/research-host", expected, actual)


def validate(grant):
    fields(grant, "/grant", ("project", "grant", "budget", "engine", "request"))
    for key in ("project", "grant"):
        value = grant[key]
        check(type(value) is str and re.fullmatch("[a-zA-Z0-9_-]{1,64}", value), "E_SCOPE", key)
    check(type(grant["budget"]) is int and 1 <= grant["budget"] <= 4096, "E_BUDGET", "1..4096 total actions")
    req = grant["request"]
    if grant["engine"] == "cover":
        fields(req, "/request", ("data", "goal", "budget", "absent", "withdraw"))
        research_session.cover_discovery._scope(req["data"], req["goal"])
        for k in ("absent", "withdraw"):
            check(type(req[k]) is list and all(type(s) is str and s for s in req[k]), "E_SCOPE", k)
    else:
        check(grant["engine"] == "transfer", "E_SCOPE", "cover or transfer")
        fields(req, "/request", ("schema", "goals", "library", "budget", "allow", "hints"))
        check(type(req["allow"]) is list and all(type(a) is str for a in req["allow"]) and
              sorted(req["allow"]) == sorted(research_transfer.PERMISSIONS), "E_AUTHORITY", "edit authority")
    check(type(req["budget"]) is int and 1 <= req["budget"] <= 256, "E_BUDGET", "1..256 search actions")


@contextmanager
def exclusive(path, create):
    # Lock a separate file. SQLite opens and closes the journal during every transition.
    check(os.name == "posix", "E_SCOPE", "POSIX host")
    import fcntl
    with path.with_suffix(".lock").open("a+b") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as exc:
            raise Diagnostic("E_BUSY", "/state", "idle session", "active") from exc
        if create:
            check(not path.with_suffix(".anchor").exists(), "E_STALE", "unused grant")
            path.touch(mode=0o600, exist_ok=False)
        else:
            check(path.is_file() and path.stat().st_size > 0, "E_JOURNAL", "existing host database")
        yield


class Account:
    def __init__(self, journal, grant, expected, create):
        self.journal = journal
        self.head = journal.scope
        self.anchor = journal.path.with_suffix(".anchor")
        self.chain = [journal.scope]
        self.balance = grant["budget"]
        self.ceiling = grant["request"]["budget"]
        self.history = []
        self.last = None
        self.revoked = False
        self.run = None
        journal.rebuild(2*grant["budget"]+2, 4096, self.transition, expected=expected)

        if not create:
            # A crash after a DB commit may leave the anchor one transaction behind.
            # A restored DB may never precede or diverge from the published anchor.
            check(self.anchor.is_file() and self.anchor.read_text("ascii") in self.chain[-2:],
                  "E_STALE", "host checkpoint in current history")
            if self.anchor.read_text("ascii") != self.chain[-1]:
                self.publish()

    def publish(self):
        with tempfile.NamedTemporaryFile(dir=self.anchor.parent, delete=False) as temp:
            temp.write(self.journal.end[1].encode("ascii"))
            temp.flush()
            os.fsync(temp.fileno())
        os.replace(temp.name, self.anchor)
        fd = os.open(self.anchor.parent, os.O_RDONLY)
        try:
            os.fsync(fd)
        finally:
            os.close(fd)

    def transition(self, event):
        op = event.get("op")
        check(not self.revoked, "E_AUTHORITY", "live grant")
        if op == "init":
            check(self.run is None and type(event.get("run")) is str, "E_JOURNAL", "single creation")
            self.run = event["run"]
        else:
            check(self.run is not None, "E_JOURNAL", "initialized state")
            if op == "revoke":
                self.revoked = True
            elif op == "reserve":
                target = event["limit"]
                prior = self.last["limit"] if self.last else 0
                check(type(target) is int and prior < target <= self.ceiling, "E_BUDGET", "increasing bounded horizon")
                # Rebuild the old result, then execute from scratch at the new horizon.
                # No cached proof has authority. Both executions are charged.
                cost = prior + target
                check(cost <= self.balance, "E_BUDGET", "available actions", self.balance)
                self.balance -= cost
                self.history.append(dict(limit=target, prior=prior, charged=cost, status="interrupted",
                                         started_ns=event["started_ns"]))
            else:
                check(op in ("finish", "error") and self.history and
                      self.history[-1]["status"] == "interrupted", "E_JOURNAL", "pending reservation")
                row = self.history[-1]
                row.update(status=op, wall_ns=event["wall_ns"], cpu_ns=event["cpu_ns"])
                if op == "finish":
                    used = event["used"]
                    check(type(used) is int and 0 <= used <= row["limit"], "E_EVIDENCE", "bounded work")
                    actual = used + (self.last["used"] if self.last else 0)
                    self.balance += row["charged"]-actual
                    row.update(used=used, charged=actual, report=event["report"], outcome=event["outcome"])
                    self.last = row
                else:
                    row.update(reason=event["reason"])
        self.head = identity(SCHEMA, [self.head, event])
        result = dict(balance=self.balance, attempts=len(self.history), revoked=self.revoked)
        self.chain.append(checkpoint(self.chain[-1], event, self.head, result))
        return self.head, result

    def append(self, op, **data):
        event = dict(op=op, **data)
        head, result = self.transition(event)
        token = checkpoint(self.journal.end[1], event, head, result)
        self.journal.commit(event, head, result, token)
        self.publish()

    def view(self):
        return dict(run=self.run, checkpoint=self.journal.end[1], remaining=self.balance,
                    history=self.history, revoked=self.revoked, acceptance="open")


def execute(grant, pin, limit):
    req = dict(grant["request"], budget=limit)
    if grant["engine"] == "cover":
        return research_session.run(**req, baseline=pin)
    return research_transfer.research(req, pin)


def cpu_ns():
    t = os.times()
    return int((t.user+t.system+t.children_user+t.children_system)*10**9)


def host(root, grant, pin, action, *, expected=None, limit=None):
    validate(grant)
    check(action in ("init", "inspect", "advance", "revoke"), "E_SCOPE", "host operation")
    check((expected is not None) == (action in ("advance", "revoke")) and
          (limit is not None) == (action == "advance"), "E_SCOPE", "checkpoint and limit for operation")
    directory = Path(root).resolve(strict=True)
    path = directory / (identity("research.grant", [grant["project"], grant["grant"]])+".sqlite")
    manifest = dict(schema=SCHEMA, authority=grant, pin=pin, location=str(path))
    with exclusive(path, action == "init"):
        ledger = VerifiedJournal(path, manifest)
        account = Account(ledger, grant, expected, action == "init")
        if action == "init":
            account.append("init", run=secrets.token_hex(16))
        check(account.run is not None, "E_JOURNAL", "initialized grant")
        if action == "revoke":
            account.append("revoke")
        if action != "advance":
            return account.view()
        check(not account.revoked, "E_AUTHORITY", "active grant")
        check(freeze.verify(expect=pin)["status"] == "unchanged", "E_VERSION", "frozen baseline")
        start, cpu = time.monotonic_ns(), cpu_ns()
        account.append("reserve", limit=limit, started_ns=time.time_ns())
        try:
            if account.last:
                previous = execute(grant, pin, account.last["limit"])
                check(identity(SCHEMA, previous) == account.last["report"], "E_REPLAY", "exact prior report")
            report = execute(grant, pin, limit)
            digest = identity(SCHEMA, report)
            outcome = report.get("stop") if "stop" in report else [r["status"] for r in report["tasks"]]
        except Exception as exc:
            account.append("error", reason=getattr(exc, "code", type(exc).__name__),
                           wall_ns=time.monotonic_ns()-start, cpu_ns=cpu_ns()-cpu)
            raise
        account.append("finish", report=digest, used=report["spent"], outcome=outcome,
                       wall_ns=time.monotonic_ns()-start, cpu_ns=cpu_ns()-cpu)
        return dict(account.view(), result=report)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("init", "inspect", "advance", "revoke"))
    parser.add_argument("root", type=Path)
    parser.add_argument("grant", type=Path)
    parser.add_argument("--baseline", required=True)
    parser.add_argument("--expect")
    parser.add_argument("--limit", type=int)
    args = parser.parse_args(argv)
    try:
        result = host(args.root, MODULE.load(args.grant, "/grant"), args.baseline,
                      args.action, expected=args.expect, limit=args.limit)
        print(json.dumps(result, separators=(",", ":"), sort_keys=True))
        return 0
    except (OSError, ValueError, RuntimeError, sqlite3.Error, subprocess.SubprocessError) as exc:
        print(json.dumps(exc.record() if isinstance(exc, Diagnostic) else dict(error=str(exc))), file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
