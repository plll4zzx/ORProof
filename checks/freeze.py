"""Compare an ORProof checkout to a P7 baseline, including additions outside Git."""
import argparse
from hashlib import sha256
import json
from pathlib import Path, PurePosixPath
import re
import stat
import sys

from .trace import ROOT

LOCK = "checks/p7.lock.json"
SCHEMA = "orproof.freeze.v1"
# Only source material is in scope. Track documentation separately from the core.
SKIP = {".git", ".tools", ".venv", "formal/.lake", "formal/bridge/.lake"}
REQUIRED = {"core/program/lower.py", "core/program/runtime.py", "frontends/program_text.py",
            "formal/kernel.py", "formal/lean-toolchain", "library/catalog.json", "library/methods.json",
            "checks/freeze.py", "checks/regression.py", "checks/packages.json"}


def _walk(root, directory):
    for path in sorted(directory.iterdir()):
        name = path.relative_to(root).as_posix()
        if name in SKIP:
            continue
        mode = path.lstat()
        if stat.S_ISLNK(mode.st_mode) or getattr(mode, "st_file_attributes", 0) & stat.FILE_ATTRIBUTE_REPARSE_POINT:
            raise ValueError("linked path in audit: "+name)
        if stat.S_ISDIR(mode.st_mode):
            yield from _walk(root, path)
        elif stat.S_ISREG(mode.st_mode):
            if path.parent.name == "__pycache__" and path.suffix == ".pyc":
                continue
            if name in {LOCK, "agent-run.sqlite", "agent-run.sqlite-wal", "agent-run.sqlite-shm",
                        "agent-run.sqlite-journal"}:
                continue
            yield name, path
        else:
            raise ValueError("non-regular source: "+name)


def inventory(root):
    files, notes = {}, {}
    for name, path in _walk(root, root):
        target = notes if name == "ORProof.md" or (name.startswith("docs/") and name.endswith(".md")) else files
        # The same tracked sources can have LF or CRLF in a Windows checkout.
        content = path.read_bytes()
        if b"\0" not in content:
            content = content.replace(b"\r\n", b"\n")
        target[name] = sha256(content).hexdigest()
    return files, notes


def _stamp(files):
    payload = json.dumps([SCHEMA, files], ensure_ascii=True, sort_keys=True, separators=(",", ":"))
    return sha256(payload.encode("ascii")).hexdigest()


def snapshot(root):
    files, _ = inventory(root)
    if not REQUIRED <= files.keys():
        raise ValueError("incomplete baseline: "+str(sorted(REQUIRED-files.keys())))
    return dict(schema=SCHEMA, id=_stamp(files), files=files)


def _addition(name):
    path = PurePosixPath(name)
    if path.parts[:2] in (("library", "p7"), ("examples", "p7")):
        if path.suffix in (".json", ".orp"):
            return "declaration"
        if path.parts[0] == "library" and path.suffix == ".lean":
            return "proof_source"
    if re.fullmatch(r"tests/test_p7_[a-z0-9_]+\.py", name):
        return "test"
    if path.parts[:2] == ("tests", "p7") and path.suffix in (".json", ".orp", ".py"):
        return "test"
    return None


def verify(root=ROOT, *, baseline=None, expect=None):
    path = Path(baseline) if baseline else root/LOCK
    saved = json.loads(path.read_bytes())
    files = saved["files"]
    if (saved.get("schema") != SCHEMA or saved.get("id") != _stamp(files)
            or not REQUIRED <= files.keys() or (expect is not None and expect != saved["id"])):
        raise ValueError("invalid or changed freeze baseline")
    actual, notes = inventory(root)
    deleted = sorted(files.keys()-actual.keys())
    changed = {k: dict(expected=files[k], actual=actual[k]) for k in sorted(actual.keys() & files.keys())
               if files[k] != actual[k]}
    additions, prohibited = {}, {}
    for key in sorted(actual.keys()-files.keys()):
        category = _addition(key)
        if category:
            additions[key] = dict(kind=category, digest=actual[key])
        else:
            prohibited[key] = actual[key]
    ok = not (changed or deleted or prohibited)
    return dict(schema="orproof.freeze-report.v1", baseline=saved["id"], external_pin=expect is not None,
                status="unchanged" if ok else "drift", protected=len(files), current=_stamp(actual),
                changed=changed, deleted=deleted, prohibited=prohibited, additions=additions,
                documentation=notes, scope="source_diff_only", extension_acceptance="open")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--snapshot", type=Path, help="write a new baseline to an unused path")
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--expect", help="baseline digest recorded independently of this checkout")
    args = parser.parse_args()
    if args.snapshot and (args.baseline or args.expect):
        parser.error("capture and comparison are separate operations")
    try:
        if args.snapshot:
            data = snapshot(ROOT)
            with args.snapshot.open("x", encoding="utf8", newline="\n") as handle:
                json.dump(data, handle, sort_keys=True, indent=2)
                handle.write("\n")
            print(json.dumps(dict(id=data["id"], protected=len(data["files"]))))
            return 0
        result = verify(baseline=args.baseline, expect=args.expect)
    except (KeyError, TypeError, ValueError, OSError) as exc:
        result = dict(status="invalid", error=str(exc))
    print(json.dumps(result, sort_keys=True, indent=2))
    return int(result["status"] != "unchanged")


if __name__ == "__main__":
    sys.exit(main())
