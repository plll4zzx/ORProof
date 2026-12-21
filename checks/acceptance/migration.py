"""Independently compare M1 privacy revisions with their Git predecessors."""
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import subprocess
from zipfile import ZipFile

ORIGINAL = "9ab37baf35e97cd51e5ef05742549eae224521b9"
PRIVACY = "f07f155eef78324281bb07204459449d5da551cf"
REPAIRED = "69fb53ab43deca0fc742e40701e39729a53c6442"
TASK_FIX = "495e2946bd9a11bd3ac9980d36cf7439822a4af2"
CLIENT_FIX = "bcee35988864dc4b3b4f9e65c129322ebd96f443"
REPAIRS = (REPAIRED, TASK_FIX, CLIENT_FIX)
PINS = {
    ORIGINAL: "62e35c2a6e7b481720ea65b4c53024f099d32ea6beaed0668a4aca0434d8a36d",
    PRIVACY: "53b6e040f7cad9c9ca0a73fad2ba9b8e956f2a708f1e8aa22afb07ba772ae158",
    REPAIRED: "6a5f367f7a0c0cee5dfd0f59d77ef5a01019c8427077d6b750fcf7be18cf63eb",
    TASK_FIX: "6976343a8620ec6e3662a6abae5be47e6cc26ab8578e4378cca17a490883aa0a",
    CLIENT_FIX: "c1a0ab9fd9d5844a721aed62f00718f6b0bb05080927c4ed35b9be5d54dd7c7d",
}
BASE = {"checks/m1.json", "core/agent.py", "tests/test_agent.py", "tests/test_m1.py"}
HOST = BASE | {"frontends/agent.py", "frontends/branch_agent.py", "tests/test_branch_agent.py"}
TASK = {"frontends/task.py", "tests/test_wire.py", "checks/m1.json", "tests/test_m1.py"}
CLIENT = {"examples/agent/branch.py", "tests/test_branch_agent.py", "checks/m1.json", "tests/test_m1.py"}
SUPPORT = {"docs/development-status.md", "docs/guides/agent.md", "docs/guides/commands.md",
           "docs/legacy/README.md", "tests/p7/relocation.py", "tests/p7/unweighted.py",
           "tests/test_p7_relocation.py", "checks/p7.lock.json"}
STEPS = ((ORIGINAL, PRIVACY, BASE, "tests/p7/p7-discovery.lock.json",
          "tests.test_agent.Agent.test_rejected_data_never_enters_diagnostics_history_or_explain"),
         (PRIVACY, REPAIRED, HOST, "tests/p7/p7-agent-privacy.lock.json",
          "tests.test_agent.Agent.test_host_failures_hide_private_paths_and_arguments"),
         (REPAIRED, TASK_FIX, TASK, "tests/p7/p7-agent-host.lock.json",
          "tests.test_wire.Boundary.test_task_rejections_hide_input_paths_and_fields"),
         (TASK_FIX, CLIENT_FIX, CLIENT, "tests/p7/p7-task-diagnostics.lock.json",
          "tests.test_branch_agent.Protocol.test_json_repair_check_undo_restart"))


def select(task_repair=False, client_repair=False):
    _assert(not (task_repair and client_repair), "ambiguous candidate")
    return CLIENT_FIX if client_repair else TASK_FIX if task_repair else REPAIRED


def _assert(condition, name):
    if not condition:
        raise ValueError("unreviewed M1 source difference: "+name)


def _read(commit):
    raw = subprocess.check_output(["git","--no-replace-objects","archive","--format=zip",commit],
                                  cwd=Path(__file__).resolve().parents[2])
    with ZipFile(BytesIO(raw)) as archive:
        _assert(archive.comment.decode() == commit, "archive identity")
        return {name:archive.read(name) for name in archive.namelist() if not name.endswith("/")}


def _lock(commit, tree):
    lock = json.loads(tree["checks/p7.lock.json"])
    files = lock["files"]
    serial = json.dumps(["orproof.freeze.v1",files],separators=(",",":"),sort_keys=True).encode()
    _assert(lock["schema"] == "orproof.freeze.v1" and
            sha256(serial).hexdigest() == lock["id"] == PINS[commit], "pin "+commit)
    for key, digest in files.items():
        raw = tree[key]
        if b"\0" not in raw:
            raw = raw.replace(b"\r\n",b"\n")
        _assert(sha256(raw).hexdigest() == digest, key)
    return files


def step(spec, before, after):
    old, new, expected, archived, added = spec
    _assert(archived not in before and after[archived] == before["checks/p7.lock.json"], archived)
    left, right = _lock(old,before), _lock(new,after)
    _assert(left.keys()==right.keys() and {k for k,v in left.items() if right[k]!=v}==expected,
            "protected inventory")
    changed = {k for k in before.keys() | after.keys() if before.get(k)!=after.get(k)}
    support = SUPPORT - {"docs/guides/agent.md"} if new == TASK_FIX else SUPPORT
    _assert(changed == expected | support | {archived} and before.keys() <= after.keys(), "Git inventory")
    registry = json.loads(before["checks/m1.json"])
    registry["safety"]["S24"].insert(1 if old == PRIVACY else 0, added)
    _assert(registry == json.loads(after["checks/m1.json"]), "prior M1 test or criterion removed")
    return dict(previous=old, commit=new, before=PINS[old], after=PINS[new], new_test=added,
                archive=archived, changed=sorted(changed),
                protected={k:dict(before=left[k],after=right[k]) for k in sorted(expected)})


def verify(commit=REPAIRED):
    _assert(commit in REPAIRS, "unregistered repair")
    result = []
    before = _read(ORIGINAL)
    for spec in STEPS:
        after = _read(spec[1])
        result.append(step(spec, before, after))
        if spec[1] == commit:
            return result
        before = after
    raise ValueError("missing migration")
