"""Run separately on a POSIX host with descriptor-relative file access."""
from contextlib import nullcontext, redirect_stdout
from copy import deepcopy
from io import BytesIO, StringIO
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import Mock, patch

from core import admission
from frontends import guarded
from tests.test_guarded import POLICY, NOW, REQUEST, raw


class SharedStorage(TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.path = self.root/"policy.json"
        self.path.write_bytes(POLICY.read_bytes())
        self.policy = guarded.read_policy(self.path)
        self.grant = admission.authorize(self.policy, "research", REQUEST, NOW)
        self.scope = ("orproof", "research")
        self.base = self.root.joinpath(*self.scope)
        task = json.loads((guarded.ROOT/self.grant["task"]["path"]).read_bytes())
        for ref in [self.grant["task"], self.grant["changes"], *task["imports"].values()]:
            relative = ref["path"]
            target = self.base/relative
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes((guarded.ROOT/relative).read_bytes())

    def test_no_fallback_and_no_aliases(self):
        scoped = admission.snapshot(self.root, self.grant, namespace=self.scope)
        self.assertEqual(scoped, admission.snapshot(guarded.ROOT, self.grant))
        for project, actor in (("second", "research"), ("orproof", "guest")):
            other = self.root/project/actor
            other.parent.mkdir(exist_ok=True)
            with self.assertRaises(FileNotFoundError):
                admission.snapshot(self.root, self.grant, namespace=(project, actor))
            other.symlink_to(self.base, target_is_directory=True)
            with self.assertRaises(OSError):
                admission.snapshot(self.root, self.grant, namespace=(project, actor))
        os.link(self.base/self.grant["changes"]["path"], self.root/"alias")
        with self.assertRaisesRegex(admission.Denied, "file"):
            admission.snapshot(self.root, self.grant, namespace=self.scope)

    def test_policy_is_read_again_after_atomic_replacement(self):
        new = self.root/"replacement"
        replacement = deepcopy(self.policy)
        replacement["cases"].pop("schedule")
        new.write_bytes(raw(replacement))
        new.replace(self.path)
        with self.assertRaisesRegex(admission.Denied, "case"):
            admission.authorize(guarded.read_policy(self.path), "research", REQUEST, NOW)
        new.symlink_to(self.path)
        with self.assertRaises(OSError):
            guarded.read_policy(new)

    def test_command_reloads_host_policy_before_releasing_receipt(self):
        args = ["--actor", "research", "--shared-project", "orproof",
                "--root", str(self.root), "--policy", str(self.path),
                "--sdk", ".", "--key-file", "unused", "--baseline", "0"*64]
        active = []
        def worker(base, *args):
            active.append(base)
            changed = self.root/"revoked"
            changed.write_bytes(raw(dict(self.policy, cases={})))
            changed.replace(self.path)
            return "proved", "1"*64

        stdout = StringIO()
        with patch.object(guarded.sys, "platform", "linux"), \
             patch.object(guarded.sys, "stdin", Mock(buffer=BytesIO(raw(REQUEST)))), \
             patch.object(guarded, "now", return_value=NOW), \
             patch.object(guarded, "key_bytes", return_value=b"x"*32), \
             patch.object(guarded, "supervise", return_value=nullcontext()), \
             patch.object(guarded, "stage"), \
             patch.object(guarded, "verify", side_effect=worker), redirect_stdout(stdout):
            self.assertEqual(guarded.main(args), 1)
        self.assertEqual(len(active), 1)
        self.assertFalse(active[0].exists())
        reply = json.loads(stdout.getvalue())
        self.assertEqual(reply.pop("request_ref"), admission.tagged(
            b"x"*32, "request", ["orproof", "research", raw(REQUEST).hex()]))
        self.assertEqual(reply, guarded.rejected(admission.Denied("case")))
