"""Real Lean module reuse and fail-closed checks independent of a problem family."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic, identity
from core.wire import REPORT
from formal import family_reuse as reuse, kernel
from frontends import family_evidence as cli

NAMES = ["A.fact", "A.sourceOptimal", "A.translation", "A.checked"]
PROFILE = dict(proof=[{}], declarations=NAMES, context=dict(actions="all"), namespace="A", target=None)
LIB = "theorem A.fact : True := trivial\nrun_cmd ORProof.audit `A.fact"
TAIL = """
theorem A.sourceOptimal : x = 1 := rfl
theorem A.translation : True := A.fact
theorem A.checked : True := A.translation
""" + "".join(f"run_cmd ORProof.audit `{n}\n" for n in NAMES[1:])


def sections(value, library=LIB):
    return "import ORProof.Audit", f"def x : Nat := {value}", [library, TAIL], "", []


def revision(key, parent):
    return SimpleNamespace(task_ref="fixed", id=key, index=lambda:dict(parent=parent))


class FamilyReuse(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.version = kernel.build(kernel.ROOT)

    def setUp(self):
        work = TemporaryDirectory(dir=kernel.ROOT/".lake")
        self.addCleanup(work.cleanup)
        self.session = reuse.Session(Path(work.name), dict(shared=1))

    def check(self, *args):
        return self.session.check(args[0], PROFILE, revision(*args[1:]), self.version)

    def test_only_an_independent_library_can_be_shared(self):
        for count in (True, 0, -1, 2):
            with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                reuse.partition(sections(1), PROFILE, count)
        for name in ("A.checked", "A.unlisted"):
            with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                reuse.partition(sections(1, LIB.replace("A.fact", name)), PROFILE, 1)
        with self.assertRaisesRegex(Diagnostic, "E_PROOF"):
            self.check(sections(1, LIB.replace("True := trivial", "x = 1 := rfl")), "a", None)
        self.assertFalse(self.session.rows)
        with self.assertRaisesRegex(Diagnostic, "E_VERSION"):
            self.check(sections(1), "b", "another")

    def test_program_uses_current_definition_and_never_supplies_a_cached_theorem(self):
        with patch.object(self.session, "_compile", wraps=self.session._compile) as build:
            self.assertEqual(self.check(sections(1), "a", None)[0], "accepted")
            status, audit, _ = self.check(sections(2), "b", "a")
            self.assertNotEqual(status, "accepted")
            self.assertIn("sorryAx", audit["A.sourceOptimal"])
            self.assertEqual(self.check(sections(1), "c", "b")[0], "accepted")
            self.assertEqual(build.call_count, 1)
            self.assertEqual(self.check(sections(1, LIB+"\n"), "d", "c")[0], "accepted")
            self.assertEqual(build.call_count, 2)
        self.assertEqual([r["modules_checked"] for r in self.session.rows], [2,1,1,2])

    def test_artifact_substitution_cannot_authorize_an_import(self):
        self.check(sections(1), "a", None)
        compiled, = self.session.work.glob("*.olean")
        compiled.write_bytes(b"changed")
        with patch.object(self.session, "_revision", side_effect=AssertionError):
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                self.check(sections(1), "b", "a")

    def test_cold_disagreement_even_on_types_is_fatal(self):
        binding = dict(profile="Example.json", profile_pin="a"*64)
        for code, cold in [(0, True), (0, 2), (1, 1)]:
            result = SimpleNamespace(returncode=code, stdout=REPORT.encode(dict(reads=cold), "/test"))
            with patch.object(cli.subprocess, "run", return_value=result), self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                cli.compare("{}", None, binding, dict(reads=1))

    def test_replay_rebuilds_the_work_even_with_a_new_digest(self):
        args = "{}", None, "base", "Example.json", "pin"
        modes = []
        def reconstruct(*args, session, details, array_facts):
            modes.append(array_facts)
            session.rows.append(dict(revision="a", hits=[], modules=[dict(key="k", declarations=["A.fact"])]))
            return dict(revisions=[dict(revision="a", goals={})])
        with patch.object(cli, "check_baseline"), patch.object(cli, "compare"), \
                patch.object(kernel, "build"), patch.object(cli.family, "package", return_value=(PROFILE,)), \
                patch.object(cli, "reconstruct", side_effect=reconstruct):
            original, pin = cli.review(*args, shared=1)
            checked, checked_pin = cli.review(*args, shared=1, array_facts=True)
            self.assertNotEqual(pin, checked_pin)
            self.assertNotIn("array_facts", original["binding"])
            self.assertIs(checked["binding"]["array_facts"], True)
            for saved, digest, mode in [(original, pin, True), (checked, checked_pin, False)]:
                with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                    cli.review(*args, shared=1, saved=saved, expected=digest, array_facts=mode)
            self.assertEqual(modes, [False, True])
            wrong = deepcopy(original)
            wrong["reuse"][0]["declarations"]["reused"].append("A.fact")
            for shared, saved, digest in [(1, wrong, identity(wrong["schema"], wrong)), (None, original, pin),
                                          (2, original, pin)]:
                with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                    cli.review(*args, saved=saved, expected=digest, shared=shared)
