"""S02 checks for real transitive dependencies and for the host receipt boundaries."""
from contextlib import nullcontext
import json
from pathlib import Path
from subprocess import CompletedProcess
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import Mock, patch

from core.admission import Denied
from core.math import Diagnostic
from formal import branch_cache, kernel
from formal.isolated import LeanHost, VECTOR_EXIT, audit_ref
from frontends import guarded
from tests.p7 import shipping
from tests.p7.evidence import Mismatch


def records(names):
    return "".join("ORPROOF_AXIOMS "+n+" \n" for n in names)


class Audit(TestCase):
    def test_kernel_policy(self):
        kernel.build(kernel.ROOT)
        for decl, expected, dependencies in (
            ("theorem probe : True = True := propext Iff.rfl", "accepted", ["propext"]),
            ("theorem probe : True := Classical.choice ⟨True.intro⟩", "accepted", ["Classical.choice"]),
            ("theorem probe : Quot.mk (fun _ _ : Nat => True) 0 = Quot.mk _ 1 := Quot.sound trivial",
             "accepted", ["Quot.sound"]),
            ("axiom inputT : Type\ntheorem probe (a : inputT) : a = a := rfl",
             "forbidden_axiom", ["inputT"]),
            ("theorem probe : True := by sorry", "forbidden_axiom", ["sorryAx"]),
            ("theorem probe : 1+1 = 2 := by native_decide", "forbidden_axiom", ["Lean.ofReduceBool"]),
            ("theorem probe : True := True.intro\nrun_cmd ORProof.audit `probe", "incomplete_audit", []),
        ):
            source = "import ORProof.Audit\n"+decl+"\nrun_cmd ORProof.audit `probe\n"
            with self.subTest(decl=decl):
                status, axioms, log = kernel.check_module(kernel.ROOT, source, ["probe"])
                self.assertEqual((status, axioms), (expected, {"probe": dependencies}), log[-400:])

    def test_exact_declarations_and_dependencies(self):
        row = "ORPROOF_AXIOMS A.B Classical.choice,Quot.sound,propext\r\n"
        names = ["A.B", "probe"]
        log = "note: test\n"+records(["probe"])+row
        self.assertEqual(kernel.audit_result(0, log, names),
                         ("accepted", {"probe": [], "A.B": sorted(kernel.APPROVED_AXIOMS)}))
        for extra in ("ORPROOF_AXIOMS", "ORPROOF_AXIOMS omitted ", "ORPROOF_AXIOMS x",
                      " ORPROOF_AXIOMS x ", row, "ORPROOF_FORBIDDEN sorryAx"):
            with self.subTest(extra=extra):
                self.assertNotEqual(kernel.audit_result(0, log+extra, names)[0], "accepted")
        for expected in ([], names[:1], names+["probe"], names+["missing"], ["A..B"], [""]):
            self.assertEqual(kernel.audit_result(0, log, expected)[0], "incomplete_audit")
        for deps in ("propext,propext", "propext,", ",propext", "propext Quot.sound", "sorryAx",
                     "Classical.choice,Lean.ofReduceBool", "Other.choice", "propext,unknown"):
            line = "ORPROOF_AXIOMS probe "+deps
            self.assertNotEqual(kernel.audit_result(0, line, ["probe"])[0], "accepted")
        for code in (1, -1, None, False):
            self.assertNotEqual(kernel.audit_result(code, log, names)[0], "accepted")
        self.assertEqual(kernel.audit_result(0, "", [])[0], "incomplete_audit")
        self.assertEqual(kernel.audit_result(0, "ORPROOF_AXIOMS probe", ["probe"])[0], "incomplete_audit")

    def test_same_policy_for_transport_and_shipping(self):
        expected = ["one", "two"]
        good = records(expected)
        for log, status in ((good, "accepted"), (good+good, "incomplete_audit"),
                            (records(["one"]), "incomplete_audit"),
                            (good.replace("one ", "one sorryAx"), "forbidden_axiom")):
            result = CompletedProcess([], 0, log)
            def transport(cmd, src):
                self.assertEqual(cmd, ("check", *expected))
                return result
            token = kernel.transport.set(transport)
            try:
                self.assertEqual(kernel.check_module(kernel.ROOT, "source", expected)[0], status)
            finally:
                kernel.transport.reset(token)
            with TemporaryDirectory() as tmp, patch.object(kernel, "ROOT", Path(tmp)), \
                    patch.object(shipping.subprocess, "run", return_value=result):
                (Path(tmp)/".lake").mkdir()
                if status == "accepted":
                    self.assertEqual(shipping.check_large("source", expected), {"one": [], "two": []})
                else:
                    with self.assertRaisesRegex(Mismatch, status):
                        shipping.check_large("source", expected)

    def test_invalid_audit_does_not_enter_cache(self):
        session = branch_cache.Session()
        def compile_result(root, *args, module_dir):
            Path(args[args.index("-o")+1]).write_bytes(b"compiled")
            name = Path(args[-1]).read_text().split("ORProof.audit `")[-1].strip()
            return CompletedProcess(args, 0, "ORPROOF_AXIOMS "+name+" "+dependency+"\n")
        def stage(body):
            return session._stage([("model", (), body, ["claim"])], ["claim"], "pinned")
        with TemporaryDirectory() as tmp, patch.object(kernel, "ROOT", Path(tmp)), \
                patch.object(branch_cache, "context", return_value="same"), \
                patch.object(kernel, "lake", side_effect=compile_result) as lake:
            (Path(tmp)/".lake").mkdir()
            dependency = "propext"
            _, commit, _ = stage("one")
            commit()
            dependency = "unapproved"
            for _ in range(2):
                with self.assertRaisesRegex(Diagnostic, "forbidden_axiom"):
                    stage("two")
                self.assertEqual(session.revision, 1)
            axioms, _, result = stage("one")
            self.assertEqual(axioms, {"claim": ["propext"]})
            self.assertEqual(result["reused"], ["model"])
            self.assertEqual(lake.call_count, 3)

    def test_only_matching_exit_can_authorize_result(self):
        host = LeanHost(".", ".", ".", 0)
        host.built.add("ORProof")
        def attempt(names, source, *, rc=0, extra=""):
            with patch.object(host, "invoke", return_value=(rc, records(names)+extra)):
                host.handle(["check", *names], source)
            return audit_ref(kernel.digest(source), {n: [] for n in names})
        local = attempt(["local"], "lemma")
        self.assertFalse(host.confirms("proved", local))
        for exit_name, claim, opposite in (("verifiedExit", "proved", "refuted"),
                                           ("violatedExit", "refuted", "proved")):
            names = sorted(VECTOR_EXIT)+[exit_name]
            for missing in ("sourceDomain", "sourceReferenceDomain", "ORProof.VectorTask.evalDomain"):
                with self.subTest(missing=missing), self.assertRaisesRegex(Denied, "protocol"):
                    attempt([n for n in names if n != missing], "incomplete")
            ref = attempt(names, "body")
            self.assertTrue(host.confirms(claim, ref))
            self.assertFalse(host.confirms(opposite, ref))
            self.assertFalse(host.confirms(claim, audit_ref(kernel.digest("other"), {n: [] for n in names})))
            self.assertFalse(host.confirms(claim, audit_ref(kernel.digest("body"), {n: ["propext"] for n in names})))
            attempt(["local"], "lemma")
            self.assertTrue(host.confirms(claim, ref))
            attempt(names, "failed", rc=1)
            self.assertFalse(host.confirms(claim, ref))
            attempt(names, "body")
            with self.assertRaisesRegex(Denied, "kernel"):
                attempt(names, "body", extra=records([exit_name]))
            self.assertFalse(host.confirms(claim, ref))
        for names in ([], ["local", "local"], ["verifiedExit"], sorted(VECTOR_EXIT),
                      sorted(VECTOR_EXIT)+["verifiedExit", "violatedExit"]):
            with self.assertRaisesRegex(Denied, "protocol"):
                attempt(names, "bad")

    def test_guarded_result_requires_bound_audit(self):
        names = sorted(VECTOR_EXIT)+["verifiedExit"]
        host = LeanHost(".", ".", ".", 0)
        host.built.add("ORProof")
        with patch.object(host, "invoke", return_value=(0, records(names))):
            host.handle(["check", *names], "module")
        key = audit_ref(kernel.digest("module"), {n: [] for n in names})
        row = dict(op=["result"], claim="proved", audit=key, digest="a"*64)

        def submit(message):
            pipe = Mock()
            pipe.receive.side_effect = [json.dumps(message).encode(), b""]
            pipe.wait.return_value = 0
            with patch.object(guarded, "LeanHost", return_value=host), \
                    patch.object(guarded, "python_runtime", return_value=[]), \
                    patch.object(guarded, "mount", return_value=[]), \
                    patch.object(guarded, "sandbox", return_value=nullcontext(pipe)):
                return guarded.verify(Path("."), ".", "run", 0)

        self.assertEqual(submit(row), ("proved", row["digest"]))
        for other in (dict(row, claim="refuted"), dict(row, audit="0"*64),
                      {k:v for k,v in row.items() if k != "audit"}):
            with self.assertRaisesRegex(Denied, "protocol"):
                submit(other)
