"""Offline Linux host. Only stdin is supplied by the requesting Agent."""
import argparse
from copy import deepcopy
from datetime import datetime, timezone
from hashlib import sha256
import hmac
import json
import os
from pathlib import Path
import stat
import sys
from tempfile import TemporaryDirectory
import time

from checks import freeze
from core.admission import (Denied, HEX, LIMIT, authorize, decode, exact, need, read_at,
                            snapshot, tagged, timestamp, window)
from core.guard_state import Withdrawn, supervise, withdraw
from core.isolation import MAX_FRAME, mount, python_runtime, sandbox
from formal.isolated import LeanHost, LIBS

ROOT = Path(__file__).resolve().parents[1]
SCHEMA = "orproof.guarded-receipt.v1"
REQUEST_LIMIT = 4096
ERRORS = frozenset("""
configuration key request policy actor purpose source window case path file binding fields
task changes baseline isolation timeout budget toolchain build worker kernel protocol replay busy stopped
""".split())


def rejected(error):
    code = error.args[0] if isinstance(error, Denied) and error.args else None
    if type(code) is not str or code not in ERRORS:
        code = "unavailable"
    return dict(schema=SCHEMA, status="rejected", code=code, publication="withheld")


def stage(base, pin, inputs):
    """Copy only pinned runtime code and the bytes already admitted by the host."""
    lock = decode(read_at(ROOT, freeze.LOCK), LIMIT, "baseline")
    need(lock["schema"] == freeze.SCHEMA and lock["id"] == pin == freeze._stamp(lock["files"]),
         "baseline")
    package, ticket, data = (base/name for name in ("pkg", "ticket", "data"))
    for folder in (package, ticket, data, base/"objects"/"ORProof"):
        folder.mkdir(parents=True)
    required = {"formal/"+module.replace(".", "/")+".lean" for module in LIBS}
    required.update(("formal/lean-toolchain", "formal/lake-manifest.json", "formal/lakefile.toml",
                     "frontends/guard_worker.py", "frontends/guarded.py"))
    need(required <= lock["files"].keys(), "baseline")
    for name, digest in lock["files"].items():
        if name not in required and not (name.startswith(("core/", "formal/", "library/", "frontends/"))
                                        and name.endswith(".py")):
            continue
        content = read_at(ROOT, name)
        need(sha256(content).hexdigest() == digest, "baseline")
        target = package/name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(content)
    task, changes, files = inputs
    (ticket/"task.json").write_bytes(task)
    (ticket/"changes.json").write_bytes(changes)
    for name, content in files.items():
        target = data/name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(content)


def verify(base, sdk, operation, deadline, recheck=lambda: None):
    host = LeanHost(sdk, base/"pkg/formal", base/"objects", deadline)
    mounts = python_runtime()
    for folder in ("pkg", "data", "ticket"):
        mounts.extend(mount(base/folder, "/"+folder))
    args = ["/usr/bin/python3", "-I", "-B", "-S", "/pkg/frontends/guard_worker.py", operation]
    recheck()
    with sandbox(args, mounts, deadline) as pipe:
        for _ in range(256):
            msg = decode(pipe.receive(line=True), MAX_FRAME, "worker")
            need(type(msg) is dict and type(msg.get("op")) is list, "protocol")
            recheck()
            op = msg["op"]
            need(op != ["failure"], "worker")
            if op == ["result"]:
                exact(msg, ("op", "claim", "digest", "audit"), "protocol")
                need(msg["claim"] in ("proved", "refuted") and type(msg["digest"]) is str
                     and HEX.fullmatch(msg["digest"]) and host.confirms(msg["claim"], msg["audit"]), "protocol")
                pipe.send(b"", final=True)
                need(not pipe.receive() and pipe.wait() == 0, "worker")
                return msg["claim"], msg["digest"]
            exact(msg, ("op", "source"), "protocol")
            answer = host.handle(op, msg["source"])
            recheck()
            pipe.send(json.dumps(answer).encode()+b"\n")
        raise Denied("budget")


def now():
    return datetime.now(timezone.utc)


def read_policy(path):
    return decode(read_at(path.parent, path.name), LIMIT, "policy")


def process(raw, policy, actor, root, key, sdk, baseline, *, state_dir=None,
            shared_project=None, refresh=None):
    need(type(key) is bytes and len(key) == 32, "key")
    request = decode(raw, REQUEST_LIMIT, "request")
    # Freeze the initial host view even if an in-process provider mutates it.
    initial = deepcopy(policy)
    grant = authorize(initial, actor, request, now())
    project = initial["project"]
    namespace = None
    if shared_project is not None:
        need(shared_project == project and refresh is not None, "policy")
        namespace = (project, actor)

    def recheck():
        if refresh is not None:
            latest = refresh()
            try:
                active = authorize(latest, actor, request, now())
                need(latest["project"] == project and active == grant, "policy")
            except Denied as exc:
                raise Withdrawn(*exc.args) from exc

    need(sys.platform == "linux", "isolation")
    deadline = time.monotonic()+240
    operation = request["operation"]
    scope = [project, actor, request["case"], grant, baseline]
    if namespace is not None:
        scope.append("shared_project_actor")
    case_ref = tagged(key, "case", scope)
    grant_ref = tagged(key, "retention", [project,actor,request["case"],grant])
    with supervise(state_dir, scope=(case_ref,grant_ref)) as workspace:
        with TemporaryDirectory(dir=workspace, prefix="orproof-") as tmp:
            base = Path(tmp)
            inputs = snapshot(root, grant, namespace=namespace, recheck=recheck)
            recheck()
            stage(base, baseline, inputs)
            start = time.monotonic()
            current = now()
            window(grant, current)
            deadline = min(deadline, start + (timestamp(grant["until"]) - current).total_seconds())
            need(time.monotonic() < deadline, "timeout")
            window(grant, now())
            recheck()
            claim, digest = verify(base, sdk, operation, deadline, recheck)
        evidence = tagged(key, "evidence", [scope, claim, digest])
        if operation == "replay":
            need(hmac.compare_digest(evidence, request["expect"]), "replay")
        recheck()
    # Cleanup and synchronous audit writes also consume the grant window.
    try:
        recheck()
    except Withdrawn:
        withdraw(state_dir,case_ref)
        raise
    need(time.monotonic() < deadline, "timeout")
    window(grant, now())
    return dict(schema=SCHEMA, status="replayed" if operation == "replay" else "verified",
                case_ref=case_ref, evidence=evidence, claim=claim,
                scope="instance_decision", family="open", publication="withheld")


def key_bytes(path):
    need(sys.platform == "linux", "isolation")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as stream:
        info = os.fstat(fd)
        need(stat.S_ISREG(info.st_mode) and info.st_uid == os.geteuid() and
             info.st_mode & 0o077 == 0 and info.st_size == 32, "key")
        return stream.read(33)


class Options(argparse.ArgumentParser):
    def error(self, message):
        raise Denied("configuration")


def main(argv=None):
    request_ref = None
    try:
        parser = Options(description=__doc__, allow_abbrev=False)
        for name in ("policy", "root", "key-file", "sdk"):
            parser.add_argument("--"+name, required=True, type=Path)
        parser.add_argument("--actor", required=True)
        parser.add_argument("--baseline", required=True)
        parser.add_argument("--state-dir", type=Path)
        parser.add_argument("--shared-project")
        args = parser.parse_args(argv)
        key = key_bytes(args.key_file)
        policy = read_policy(args.policy)
        raw = sys.stdin.buffer.read(REQUEST_LIMIT+1)
        if len(raw) <= REQUEST_LIMIT:
            label = raw.hex() if args.shared_project is None else [args.shared_project, args.actor, raw.hex()]
            request_ref = tagged(key, "request", label)
        result = process(raw, policy, args.actor, args.root, key, args.sdk.resolve(), args.baseline,
                         state_dir=args.state_dir, shared_project=args.shared_project,
                         refresh=lambda: read_policy(args.policy))
    except Exception as error:
        result = rejected(error)
    if request_ref:
        result["request_ref"] = request_ref
    print(json.dumps(result, sort_keys=True))
    return int(result["status"] == "rejected")


if __name__ == "__main__":
    sys.exit(main())
