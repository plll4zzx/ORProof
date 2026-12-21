"""Portable host authorization tests. No Linux worker or trusted proof is simulated as evidence."""
from contextlib import nullcontext
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import Mock, patch

from core import admission
from frontends import guarded
from tests.test_guarded import MARKER, NOW, POLICY, REQUEST, raw


class LiveGrant(TestCase):
    def setUp(self):
        self.policy = admission.decode(POLICY.read_bytes(), admission.LIMIT, "policy")
        self.grant = self.policy["cases"]["schedule"]
        self.files = {}
        self.reads = []
        self.make_view("orproof", "research")
        self.scratch = TemporaryDirectory()
        self.addCleanup(self.scratch.cleanup)
        self.staged = []
        self.worker = Mock(return_value=("proved", "1"*64))

    def make_view(self, project, actor):
        prefix = project+"/"+actor+"/"
        refs = [self.grant["task"], self.grant["changes"]]
        task = admission.decode((guarded.ROOT/refs[0]["path"]).read_bytes(), admission.LIMIT, "task")
        for ref in refs + list(task["imports"].values()):
            name = ref["path"]
            self.files[prefix+name] = (guarded.ROOT/name).read_bytes().replace(b"\r\n", b"\n")

    def read(self, root, name, *, exclusive):
        self.assertTrue(exclusive)
        self.reads.append(name)
        if name not in self.files:
            raise FileNotFoundError(MARKER)
        return self.files[name]

    def call(self, project="orproof", actor="research", request=REQUEST, refresh=None):
        def stage(base, baseline, inputs):
            self.staged.append(base)
            self.assertEqual(len(inputs[2]), 6)

        with patch.object(guarded.sys, "platform", "linux"), \
             patch.object(guarded, "now", return_value=NOW), \
             patch.object(guarded, "TemporaryDirectory", side_effect=lambda **kw:
                          TemporaryDirectory(dir=self.scratch.name)), \
             patch.object(guarded, "supervise", return_value=nullcontext()), \
             patch.object(guarded, "stage", side_effect=stage), \
             patch.object(guarded, "verify", self.worker), \
             patch.object(admission, "read_at", side_effect=self.read):
            return guarded.process(raw(request), self.policy, actor, ".", b"a"*32, ".", "0"*64,
                                   shared_project=project, refresh=refresh or (lambda: self.policy))

    def test_project_actor_paths_and_evidence_are_disjoint(self):
        first = self.call()
        self.assertEqual(len(self.reads), 8)
        self.assertTrue(all(p.startswith("orproof/research/") for p in self.reads))
        replay = dict(REQUEST, operation="replay", expect=first["evidence"])
        self.assertEqual(self.call(request=replay)["status"], "replayed")
        self.reads.clear()
        for change in (dict(project="other"), dict(actor="other"), dict(request=dict(REQUEST, actor="other"))):
            with self.assertRaises(admission.Denied):
                self.call(**change)
        self.assertEqual(self.reads, [])
        for project, actor in (("other", "research"), ("orproof", "other")):
            self.policy.update(project=project, actor=actor)
            with self.assertRaises(FileNotFoundError):
                self.call(project, actor)
            self.make_view(project, actor)
            other = self.call(project, actor)
            for key in ("case_ref", "evidence"):
                self.assertNotEqual(first[key], other[key])
            with self.assertRaisesRegex(admission.Denied, "replay"):
                self.call(project, actor, replay)
        self.assertEqual(len(self.staged), len(set(self.staged)))
        self.assertTrue(all(not directory.exists() for directory in self.staged))

    def test_withdrawal_before_next_import_stops_staging(self):
        def refresh():
            return self.policy if not self.reads else dict(self.policy, cases={})

        with self.assertRaisesRegex(admission.Denied, "case"):
            self.call(refresh=refresh)
        self.assertEqual(len(self.reads), 1)
        self.assertFalse(self.staged)
        self.worker.assert_not_called()

    def test_inflight_changes_withhold_output_and_clean_up(self):
        for what in ("actor", "project", "owner", "fields", "until", "deleted", "unavailable"):
            start = deepcopy(self.policy)

            def replace(*args):
                if what in ("project", "actor"):
                    self.policy[what] = MARKER
                elif what == "deleted":
                    self.policy["cases"].clear()
                elif what != "unavailable":
                    self.policy["cases"]["schedule"][what] = {
                        "owner": MARKER, "fields": ["/n"], "until": "2027-04-01T00:00:00Z"}[what]
                return "proved", "1"*64

            def refresh():
                if what == "unavailable" and self.worker.called:
                    raise FileNotFoundError(MARKER)
                return self.policy

            self.worker.reset_mock()
            self.worker.side_effect = replace
            with self.subTest(what=what), self.assertRaises((admission.Denied, OSError)) as err:
                self.call(refresh=refresh)
            self.worker.assert_called_once()
            result = guarded.rejected(err.exception)
            self.assertNotIn(MARKER, str(result))
            self.assertNotIn("evidence", result)
            self.assertFalse(self.staged[-1].exists())
            self.policy = start

    def test_other_case_does_not_change_active_scope(self):
        first = self.call()
        def remove_other(*args):
            self.policy["cases"].pop("pack")
            return "proved", "1"*64

        self.worker.side_effect = remove_other
        self.assertEqual(self.call(), first)

    def test_revocation_stops_next_tool_call_or_reply(self):
        for checkpoint in (1, 2, 3):
            pipe = Mock()
            pipe.receive.return_value = raw(dict(op=["build", "ORProof"], source=None))
            host = Mock()
            host.handle.return_value = {"code": 0}
            check = Mock(side_effect=[None]*(checkpoint-1)+[admission.Denied("case")])
            with patch.object(guarded, "LeanHost", return_value=host), \
                 patch.object(guarded, "python_runtime", return_value=[]), \
                 patch.object(guarded, "mount", return_value=[]), \
                 patch.object(guarded, "sandbox", return_value=nullcontext(pipe)) as launch, \
                 self.assertRaisesRegex(admission.Denied, "case"):
                guarded.verify(Path("."), ".", "run", 0, check)
            self.assertEqual(launch.called, checkpoint > 1)
            self.assertEqual(host.handle.called, checkpoint > 2)
            pipe.send.assert_not_called()
