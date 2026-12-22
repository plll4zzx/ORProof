"""Measure S25 in a disposable Linux user directory. No kernel or isolation claims."""
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path.cwd()


def sample(pin):
    from checks import m1
    from core import admission
    from frontends import guarded as host
    from tests.test_guarded import POLICY, REQUEST, raw

    version,_,_ = m1.prepare(pin)
    if sys.platform!="linux" or os.geteuid()==0:
        raise ValueError("unprivileged Linux required")
    tests = unittest.defaultTestLoader.loadTestsFromNames(["tests.retention","tests.retention_linux",
        "tests.guarded_linux.LinuxGuard.test_host_interruption_and_exclusion",
        "tests.guarded_linux.LinuxGuard.test_guard_state_is_private_and_fail_closed"])
    names = []
    def collect(group):
        for case in group:
            if isinstance(case,unittest.TestSuite):
                collect(case)
            else:
                names.append(case.id())
    collect(tests)
    observations = m1.Observations(names)
    tests.run(observations)
    policy = host.read_policy(POLICY)
    key = os.urandom(32)
    with TemporaryDirectory() as tmp:
        state = Path(tmp)/"host"
        opened = []
        approved = admission.approved
        def read(*args):
            opened.append(len(opened))
            return approved(*args)
        def issue(refresh):
            try:
                host.process(raw(REQUEST),policy,"research",ROOT,key,".",pin,
                             state_dir=state,refresh=refresh)
            except admission.Denied as error:
                return str(error)
            raise ValueError("revoked work accepted")

        with patch.object(admission,"approved",side_effect=read), patch.object(
                host,"verify",side_effect=AssertionError("started worker")) as worker:
            removed = issue(lambda: dict(policy,cases={}) if opened else policy)
            before = len(opened)
            denied = issue(lambda: policy)
        journal, = state.glob("copy-*.json")
        row = json.loads(journal.read_bytes())
        impact = dict(first=removed, restored=denied, reads=[before,len(opened)-before],
                      calls=worker.call_count, files=len(list(state.glob("scratch-*"))),
                      status=row["state"], withdrawn=row["withdrawn_ns"]>0, cleared=row["cleared_ns"]>0,
                      permissions=journal.stat().st_mode & 0o777, fields=sorted(row))
    if m1.prepare(pin)[0]!=version:
        raise ValueError("version changed")
    return dict(schema="orproof.retention-observations.v1",version=version,
                collector=sha256(Path(__file__).read_bytes().replace(b"\r\n",b"\n")).hexdigest(),
                runtime=dict(system=platform.system(),machine=platform.machine(),python=platform.python_version()),
                tests=observations.observed,incidents=observations.incidents,ran=observations.testsRun,
                impact=impact,acceptance="open",verifier="substituted")


if __name__=="__main__":
    sys.path.insert(0,str(ROOT))
    print(json.dumps(sample(sys.argv[1]),sort_keys=True,indent=2))
