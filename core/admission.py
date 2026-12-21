"""Host-owned grants. Untrusted requests contain no paths or execution options."""
from datetime import datetime, timezone
from hashlib import sha256
import hmac
import json
import os
import re
import stat

from core.wire import MODULE, REPORT

ROLES = ("problem", "instance", "contract", "analysis", "program", "library")
LIMIT = MODULE.size
HEX = re.compile("[0-9a-f]{64}")
LABEL = re.compile("[a-zA-Z0-9_-]{1,64}")


class Denied(Exception):
    """Only these host constants, never input values, cross the public boundary."""


def need(ok, code):
    if not ok:
        raise Denied(code)


def exact(obj, names, code="policy"):
    need(type(obj) is dict and set(obj) == set(names), code)


def tagged(key, kind, value):
    data = json.dumps([kind, value], sort_keys=True, separators=(",", ":"), allow_nan=False).encode()
    return hmac.digest(key, data, "sha256").hex()


def decode(raw, limit, code):
    need(type(raw) is bytes and 0 < len(raw) <= limit, code)
    try:
        bounds = MODULE if limit <= LIMIT else REPORT
        return bounds.parse(bounds.text(raw, "/"), "/")
    except (ValueError, OverflowError, RecursionError):
        raise Denied(code) from None


def timestamp(value):
    need(type(value) is str and value.endswith("Z"), "window")
    try:
        return datetime.strptime(value, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc)
    except ValueError:
        raise Denied("window") from None


def window(grant, now):
    start, end = timestamp(grant["from"]), timestamp(grant["until"])
    need(start <= now < end, "window")


def authorize(policy, actor, request, now):
    exact(policy, ("schema","project","actor","purpose","cases"))
    need(policy["schema"] == "orproof.grants.v1" and type(policy["cases"]) is dict, "policy")
    for k in ("project","actor"):
        need(type(policy[k]) is str and LABEL.fullmatch(policy[k]), "policy")
    need(actor == policy["actor"], "actor")
    exact(request, ("schema","case","purpose","operation","expect"), "request")
    need(request["schema"] == "orproof.guarded-request.v1", "request")
    need(policy["purpose"] == request["purpose"] == "verify_instance", "purpose")
    op, pin = request["operation"], request["expect"]
    need((op == "run" and pin is None) or
         (op == "replay" and type(pin) is str and HEX.fullmatch(pin)), "request")
    case = request["case"]
    need(type(case) is str and LABEL.fullmatch(case) and case in policy["cases"], "case")
    grant = policy["cases"][case]
    exact(grant, ("owner","source","purpose","from","until","task","changes","fields"))
    need(grant["source"] == "synthetic" and type(grant["owner"]) is str and
         LABEL.fullmatch(grant["owner"]), "source")
    need(grant["purpose"] == policy["purpose"], "purpose")
    window(grant, now)
    return grant


def read_at(root, name, limit=LIMIT, *, exclusive=False):
    """Resolve every component against an open directory, rejecting links and devices."""
    need(type(name) is str and len(name) <= 512 and
         all(re.fullmatch(r"[A-Za-z0-9_.-]+", p) and p not in (".","..")
             for p in name.split("/")), "path")
    dirs = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
    fd = os.open(root, dirs)
    try:
        *parents, leaf = name.split("/")
        for component in parents:
            nxt = os.open(component, dirs, dir_fd=fd)
            os.close(fd)
            fd = nxt
        f = os.open(leaf, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=fd)
        with os.fdopen(f, "rb") as stream:
            meta = os.fstat(stream.fileno())
            need(stat.S_ISREG(meta.st_mode) and meta.st_size <= limit, "file")
            need(not exclusive or meta.st_nlink == 1, "file")
            raw = stream.read(limit+1)
            need(len(raw) <= limit, "file")
            return raw.replace(b"\r\n", b"\n")
    finally:
        os.close(fd)


def approved(root, ref, *, namespace=None):
    exact(ref, ("path","sha256"), "binding")
    if namespace is None:
        raw = read_at(root, ref["path"])
    else:
        project, actor = namespace
        need(all(type(k) is str and LABEL.fullmatch(k) for k in (project, actor)), "policy")
        need(type(ref["path"]) is str, "path")
        raw = read_at(root, project+"/"+actor+"/"+ref["path"], exclusive=True)
    need(sha256(raw).hexdigest() == ref["sha256"], "binding")
    return raw


def leaf_fields(value, at="", depth=0):
    need(depth <= 32, "fields")
    if type(value) is dict and value:
        for k,v in value.items():
            part = k.replace("~","~0").replace("/","~1").replace("*","~2")
            yield from leaf_fields(v, at+"/"+part, depth+1)
    elif type(value) is list:
        if not value:
            yield at+"/*"
        for v in value:
            yield from leaf_fields(v, at+"/*", depth+1)
    else:
        yield at


def snapshot(root, grant, *, namespace=None, recheck=None):
    """Copy only the approved immutable bytes. Never mount the host data root."""
    def admit(ref):
        if recheck is not None:
            recheck()
        if namespace is None:
            return approved(root, ref)
        return approved(root, ref, namespace=namespace)

    raw = admit(grant["task"])
    task = decode(raw, LIMIT, "task")
    exact(task, ("schema","imports","editable","units","transforms"), "task")
    need(task["schema"] == "orproof.task.v1", "task")
    exact(task["imports"], ROLES, "binding")
    fields = grant["fields"]
    need(type(fields) is list and fields and all(type(f) is str for f in fields) and
         len(set(fields)) == len(fields), "fields")
    files = {}
    for role in ROLES:
        ref = task["imports"][role]
        data = admit(ref)
        name = ref["path"]
        need(name not in files, "binding")
        if role == "instance":
            obj = decode(data, LIMIT, "fields")
            need(type(obj) is dict and set(leaf_fields(obj)) == set(fields), "fields")
        files[name] = data
    changes = b"[]" if grant["changes"] is None else admit(grant["changes"])
    need(type(decode(changes, LIMIT, "changes")) is list, "changes")
    return raw, changes, files
