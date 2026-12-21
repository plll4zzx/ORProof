"""Read only the pinned git tree. The review branch never becomes the candidate."""
from contextlib import contextmanager
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

if __package__:
    from . import migration
else:
    # This module also runs as a standalone, isolated collector in the frozen tree.
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import migration

COMMIT = "9ab37baf35e97cd51e5ef05742549eae224521b9"
MERGED = "89c525db6047b014e83eab6a8b5394c45136b5abf4e82cd9e49cad5446707a64"
HERE = Path(__file__).resolve().parent
EVIDENCE = HERE/"evidence"


def checker_digest():
    code = {p.name:sha256(p.read_bytes().replace(b"\r\n",b"\n")).hexdigest()
            for p in HERE.glob("*.py") if not p.name.startswith("test_")}
    return sha256(json.dumps(code,sort_keys=True).encode()).hexdigest()


@contextmanager
def checkout(commit=COMMIT):
    if commit not in (COMMIT, *migration.REPAIRS):
        raise ValueError("candidate not registered")
    raw = subprocess.check_output(["git", "--no-replace-objects", "archive", "--format=zip", commit],
                                  cwd=HERE.parents[1])
    with TemporaryDirectory(prefix="m1-check-") as tmp, ZipFile(BytesIO(raw)) as archive:
        if archive.comment.decode() != commit:
            raise ValueError("archive commit does not match nominated candidate")
        archive.extractall(tmp)
        yield Path(tmp)


def inspect_candidate(root, regression=None, journal=None, runner=None, *, repaired=None, task_repair=None,
                      client_repair=None):
    if len({bool(regression), bool(journal), bool(runner)}) != 1:
        raise ValueError("provide both regression digest and audit checkpoint with the registered runner")
    choices = [v for v in (repaired,task_repair,client_repair) if v is not None]
    if len(choices)>1:
        raise ValueError("ambiguous candidate")
    if not choices:
        args = [COMMIT, str(EVIDENCE), MERGED]
    else:
        directory, digest = choices[0]
        args = [migration.select(task_repair is not None,client_repair is not None),
                str(Path(directory).resolve(strict=True)), digest]
    for pair in (regression, journal):
        if pair:
            args.extend([str(Path(pair[0]).resolve()), pair[1]])
    if runner:
        args.append(runner)
    cmd = [sys.executable, "-I", "-B", "-X", "utf8", str(Path(__file__).resolve()), *args]
    p = subprocess.run(cmd, cwd=root, capture_output=True, timeout=240)
    if p.returncode:
        raise ValueError("candidate evidence rejected: "+p.stderr.decode("utf8","replace").splitlines()[-1][:220])
    result = json.loads(p.stdout)
    if choices:
        result["migration"] = migration.verify(args[0])
    return result


def _collect():
    sys.path.insert(0, str(Path.cwd()))
    from checks import m1
    from core.math import load, identity
    commit, directory, merged, *reg_args = sys.argv[1:]
    evidence = Path(directory)
    saved = load(evidence/("merged.json" if commit == COMMIT else "combine.json"))
    m1.require(identity(m1.SUMMARY, saved) == merged, "unrecognized merged receipt")
    version, registry, names = m1.prepare(migration.PINS[commit])
    m1.require(set(saved["runs"]) == {"portable","linux"}, "wrong suite inventory")
    runs = {k: (load(evidence/(k+".json")), v["digest"]) for k, v in saved["runs"].items()}
    rebuilt = m1.combine(version, registry, names, runs)
    m1.require(identity(m1.SUMMARY, rebuilt) == merged and rebuilt["status"] == "observed",
               "different receipt or source")
    regression = None
    if reg_args:
        path, sha, sidecar, head, actor = reg_args
        raw = Path(path).read_bytes()
        m1.require(json.loads(raw)["audit"]["runner"] == actor, "runner not registered for this review")
        check = m1.check_regression(version, raw, sha, journal=(Path(sidecar), head))
        audit = m1.audit_log.review(Path(sidecar), head, actor)
        m1.require(audit["outcome"] == "complete", "unfinished audit")
        regression = dict(sha256=sha, head=head, runner=actor, counts=check["counts"],
                          events=audit["events"], reports=check["reports"])
    read = lambda name: (Path("docs")/name).read_text(encoding="utf8")
    plan, requirements = read("implementation-plan.md"), read("requirements.md")
    deadlines = {s: stage for stage, ids, _ in m1.table(plan,"5-5-1",3) for s in ids.split("、")}
    security = {}
    for line in requirements.splitlines():
        if line.startswith("| S") and line.split("|")[1].strip() in deadlines:
            key, title, rule, negative, owners = (s.strip() for s in line.strip("|").split("|"))
            security[key] = dict(title=title, rule=rule, negative=negative, stage=deadlines[key],
                                 requirements=owners.split("、"), tests=registry["safety"].get(key, []))
    m1.require(set(security) == m1.DUE, "incomplete security inventory")
    work = m1.packages.check([], True)["evidence"]
    rq = m1.trace.audit(require_current=True)["items"]
    deliverables = [s.split("**")[1].strip("。") for s in
                    plan.split("#### 5.3.1 ",1)[1].split("#### 5.3.2 ",1)[0].splitlines()
                    if s[:1].isdigit()]
    m1.require(len(deliverables) == 4, "incomplete M1 delivery criteria")
    print(json.dumps(dict(commit=commit, receipt=merged, version=version, layers=registry["layers"],
                          safety=security, requirements=rq, packages=work, tests=rebuilt["tests"],
                          deliverables=deliverables, regression=regression)))


if __name__ == "__main__":
    _collect()
