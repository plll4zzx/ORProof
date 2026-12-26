"""Keep the answer fixed while changing the source of a joint receipt."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from orproof import packing, rounding_search as search
from tests.test_p7_packing import MODEL, POINT
from tests.test_p7_half_integral import proof, TRIANGLE


class Binding(TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        (self.root/"proof").mkdir()
        self.cert = proof([TRIANGLE], [[3,1]])
        self.inputs = dict(model=packing.digest(MODEL), point=packing.digest(POINT),
                           program=search.program(), rounds=1, kernel="stream")
        self.trace = b"".join(search.encoded(dict(step=i, certificate=packing.digest(self.cert)))
                              .replace(b"\n", b"")+b"\n" for i in range(2))
        self.claim = dict(status="kernel_optimal", lower=-1, upper=-1,
                          original_model_kernel_proof="optimal")
        self.runtime = dict(selected=1, certificate_sha256=packing.digest(self.cert),
                            program_correspondence="open", lower=-1, upper=-1)
        self.seal()

    def seal(self):
        def save(name, data):
            (self.root/name).write_bytes(data)
            return packing.digest(data)
        for i in range(2):
            save(f"proposal{i}.json", self.cert)
        inputs = save("input.json", search.encoded(self.inputs))
        trace = save("trace.jsonl", self.trace)
        runtime = save("runtime.json", search.encoded(dict(input_sha256=inputs, trace_sha256=trace,
                                                         **self.runtime)))
        report = save("proof/report.json", search.encoded(self.claim))
        joint = dict(input=inputs, trace=trace, runtime=runtime, proof=report,
                     program_correspondence="open", **self.claim)
        self.pin = save("joint.json", search.encoded(joint))

    def check(self, model=MODEL, point=POINT):
        return search.bundle(self.root, self.pin, model, point)

    def test_bind(self):
        self.assertEqual(self.check()[:2], ("stream", self.cert))
        for args in [(MODEL.replace(b"warehouse", b"other"),), (MODEL, POINT+b"b 0\n")]:
            with self.assertRaisesRegex(ValueError, "wrong model or point"):
                self.check(*args)
        with self.assertRaisesRegex(ValueError, "wrong joint"):
            search.bundle(self.root, "0"*64, MODEL, POINT)
        with patch.object(search, "program", return_value={"changed.py":"0"*64}):
            with self.assertRaisesRegex(ValueError, "program revision"):
                self.check()

    def test_trace_and_all_proposals(self):
        for name, reason in [("trace.jsonl","trace"), ("proposal0.json","proposal 0"),
                             ("proposal1.json","proposal 1"), ("runtime.json","runtime"),
                             ("proof/report.json","proof")]:
            with self.subTest(name=name):
                self.seal()
                with (self.root/name).open("ab") as f:
                    f.write(b" ")
                with self.assertRaisesRegex(ValueError, "changed "+reason):
                    self.check()

    def test_incomplete_and_reordered(self):
        self.trace = b"".join(reversed(self.trace.splitlines(keepends=True)))
        self.seal()
        with self.assertRaisesRegex(ValueError, "changed proposal 0"):
            self.check()
        self.trace = self.trace.splitlines(keepends=True)[1]
        self.seal()
        with self.assertRaisesRegex(ValueError, "incomplete trace"):
            self.check()

    def test_semantic_identity(self):
        def result(key, seconds):
            return search.semantics(dict(**self.claim, seconds=seconds,
                modules=[dict(key=key, seconds=seconds, seal=str(seconds), declarations=["result"])]))
        self.assertEqual(result("a", 1), result("a", 2))
        self.assertNotEqual(result("a", 1), result("b", 1))
