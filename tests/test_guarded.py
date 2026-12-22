"""Portable admission tests. Native checks live in tests.guarded_linux."""
from contextlib import nullcontext
import json
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core import admission as a
from frontends import guarded as g

POLICY = g.ROOT/"examples/guarded/policy.json"
PIN = json.loads((g.ROOT/g.freeze.LOCK).read_bytes())["id"]
MARKER = "PRIVATE_FIELD_MUST_NOT_ESCAPE"
REQUEST = dict(schema="orproof.guarded-request.v1", case="schedule", purpose="verify_instance",
               operation="run", expect=None)
NOW = a.timestamp("2027-04-01T00:00:00Z")


def raw(obj):
    return json.dumps(obj).encode()


class Admission(TestCase):
    def setUp(self):
        self.policy = json.loads(POLICY.read_bytes())
        self.grant = self.policy["cases"]["schedule"]

    def test_grant_scope_and_dates(self):
        grant = a.authorize(self.policy, "research", REQUEST, NOW)
        self.assertIs(grant, self.grant)
        a.window(grant, a.timestamp(grant["from"]))
        for field, value in (("source","unknown"), ("owner",""), ("purpose","publish"),
                             ("from","2030-04-01T00:00:00Z"), ("until","2027-04-01T00:00:00Z")):
            with patch.dict(grant, {field:value}), self.assertRaises(a.Denied):
                a.authorize(self.policy, "research", REQUEST, NOW)
        for change in (dict(actor="research"), dict(root="/"), dict(case="../schedule"),
                       dict(purpose="train"), dict(operation="replay"), dict(expect="f"*64)):
            with self.assertRaises(a.Denied):
                a.authorize(self.policy, "research", dict(REQUEST, **change), NOW)
        with self.assertRaisesRegex(a.Denied, "actor"):
            a.authorize(self.policy, "different", REQUEST, NOW)
        for value in (b'{"case":1,"case":2}', b'\xff', b'[]'*3000):
            with self.assertRaises(a.Denied):
                a.decode(value, g.REQUEST_LIMIT, "request")

    def test_field_allowlist(self):
        def fetch(root, ref):
            return (root/ref["path"]).read_bytes().replace(b"\r\n", b"\n")
        with patch.object(a, "approved", fetch):
            self.assertEqual(len(a.snapshot(g.ROOT, self.grant)[2]), 6)
            for fields in (["/p/*"], ["/p/*","/n","/secret"], ["/n","/n","/p/*"], []):
                with patch.dict(self.grant, fields=fields), self.assertRaisesRegex(a.Denied, "fields"):
                    a.snapshot(g.ROOT, self.grant)
        obj = {"a/b":[{"*":1},{"~":2}]}
        self.assertEqual(list(a.leaf_fields(obj)), ["/a~1b/*/~2", "/a~1b/*/~0"])

    def test_minimal_errors(self):
        for error in (ValueError(MARKER), a.Denied(MARKER), OSError(MARKER)):
            self.assertEqual(g.rejected(error), dict(schema=g.SCHEMA, status="rejected",
                                                     code="unavailable", publication="withheld"))
        cli = subprocess.run([sys.executable, "-B", "-m", "frontends.guarded", "--root", MARKER],
                             cwd=g.ROOT, capture_output=True)
        self.assertNotEqual(cli.returncode, 0)
        self.assertEqual(cli.stderr, b"")
        self.assertEqual(json.loads(cli.stdout), g.rejected(a.Denied("configuration")))

    def test_replay_binding_and_expiry(self):
        def execute(req, key=b"a"*32):
            return g.process(raw(req), self.policy, "research", g.ROOT, key, ".", PIN)
        with patch.object(g.sys, "platform", "linux"), patch.object(g, "snapshot"), \
             patch.object(g, "stage"), patch.object(g, "supervise", side_effect=lambda _, *, scope, final_check: nullcontext()), \
             patch.object(g, "TemporaryDirectory", side_effect=lambda **kw: TemporaryDirectory()), \
             patch.object(g, "verify", return_value=("refuted","1"*64)), patch.object(g, "now", return_value=NOW) as clock:
            original = execute(REQUEST)
            replay = dict(REQUEST, operation="replay", expect=original["evidence"])
            self.assertEqual(execute(replay)["status"], "replayed")
            with self.assertRaisesRegex(a.Denied, "replay"):
                execute(replay, key=b"b"*32)
            with patch.dict(self.grant, owner="new"), self.assertRaisesRegex(a.Denied, "replay"):
                execute(replay)
            clock.side_effect = [NOW, NOW, NOW, a.timestamp(self.grant["until"])]
            with self.assertRaisesRegex(a.Denied, "window"):
                execute(replay)
