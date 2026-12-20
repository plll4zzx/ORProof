"""The kernel must reject mismatches even when Python's certificate checker is bypassed."""
from copy import deepcopy
from importlib.util import find_spec
import os
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless
from unittest.mock import patch

from core.math import Diagnostic, load
from core.semantics import reify
from core.synthesis import branch_policy, face
from core.synthesis.branch_search import feedback
from core.transforms.symbolic import endpoints
from formal import face_link, kernel
from formal.branch_bound import certify
from frontends import branch_trial, face_trial
from frontends.face_link import audit
from frontends.mps import PILOT, read_file, registered
from tests.test_branch_bound import RAW, SOLVER, plan
from tests.test_branch_trial import EX, trial


class Link(TestCase):
    @classmethod
    def setUpClass(cls):
        # At L the unrounded target bound is 10/4, not the integer bound 3.
        cls.raw = RAW.replace(b"u first 1 second 1", b"u first 2 second 2").replace(
            b"b first 1 second 3", b"b first 2 second 4")
        proposal = dict(weights=[{"rat": [1, 4]}]*2)
        act = dict(path="", variable="y0", cut=3, method="provided", left=proposal["weights"], right=[0, 0])
        request = dict(plan(act), goal=dict(kind="upper", value=7))
        cls.receipt = certify(cls.raw, proposal, request)
        target = reify(endpoints(cls.raw)[1])
        remaining = dict(attempts=2, splits=1)
        obligations = branch_policy.explain(cls.receipt, dict(split=["L"], weights=[]), remaining)
        reply = dict(result=dict(target=target, request=request, proposal=proposal),
                     remaining=remaining, obligations=obligations)
        cls.choice = face.select(feedback(reply), [])
        why = cls.choice["reason"]
        why["origins"] = face_trial.origins(target, why["equality"])
        cls.data = face_link.candidate(reply, cls.choice)
        build = kernel.lake(kernel.ROOT, "build", "ORProof.FaceLink")
        if build.returncode:
            raise RuntimeError(build.stdout)

    def compile(self, data):
        with patch("formal.face.verify", side_effect=AssertionError):
            return face_link.generate(self.raw, None, self.receipt, self.choice, data)

    def test_checked_leaf_and_exclusion(self):
        self.assertEqual(self.data["path"], "L")
        self.assertEqual(self.data["price"]["residual"], 10)
        self.assertEqual(self.data["price"]["normalized"], 3)
        code, names = self.compile(self.data)
        status, axioms, log = kernel.check_module(kernel.ROOT, code, names)
        self.assertEqual(status, "accepted", log[-1400:])
        for name in ("sameModel", "rebuilt", "leafIdentity", "formsFromTask", "objectiveFromTask",
                     "linked0", "linked1", "excludeIntegerContact", "ORProof.FaceLink.integral"):
            self.assertIn(name, axioms)
        self.assertIn("(problem subL).feasible () x", code)

    def test_independent_rejection_by_the_kernel(self):
        def cases():
            for label in ("row", "direction", "endpoint"):
                d = deepcopy(self.data)
                if label == "row":
                    d["task"]["scenarios"][0]["rows"].reverse()
                elif label == "direction":
                    d["task"]["direction"] = "maximize"
                else:
                    d["task"]["variables"][0]["hi"] = 4
                yield label, "taskMatch", d
            d = deepcopy(self.data)
            d["price"] = self.receipt["tree"]["steps"][0]["children"][1]["certificate"]
            yield "sibling price", "multipliersMatch", d
            d = deepcopy(self.data)
            d["path"] = "R"
            yield "sibling path", "requestedPath", d
            d = deepcopy(self.data)
            d["price"]["residual"] = d["price"]["denominator"]*d["price"]["normalized"]
            yield "integer rounding", "exactResidual", d
            d = deepcopy(self.data)
            d["checked"]["gap"][0] -= 2
            yield "wrong gap", "objectiveFromTask", d
            d = deepcopy(self.data)
            d["proof"]["atoms"][0]["source"][1] = 1
            yield "source index", "selectedSources", d
            d = deepcopy(self.data)
            d["origins"][0]["name"] = "other"
            yield "source name", "selectedNames", d
            d = deepcopy(self.data)
            d["proof"]["atoms"][0]["form"][1] += 1
            yield "forged row", "formsFromTask", d
            d = deepcopy(self.data)
            d["checked"]["fixed"][0]["value"]["rat"][0] += 1
            yield "forged ratio", "linked0", d

        for label, theorem, data in cases():
            with self.subTest(label=label):
                code, names = self.compile(data)
                status, _, log = kernel.check_module(kernel.ROOT, code, names)
                self.assertNotEqual(status, "accepted")
                line = next(i for i, s in enumerate(code.splitlines(), 1) if s.startswith("theorem "+theorem+" "))
                self.assertTrue(any(f"Replay.lean:{j}:" in log for j in range(line, line+4)), log[-1200:])


class Replay(TestCase):
    def test_archived_root_and_tampered_receipt(self):
        spec = face_trial.register(trial(), RAW)
        with TemporaryDirectory() as tmp:
            first = face_trial.run(spec, RAW, None, Path(tmp)/"trial.db", steps=1)
        frozen = deepcopy(first)
        with patch(SOLVER, side_effect=AssertionError):
            checked = audit(spec, RAW, None, first)
            self.assertEqual(checked["solver_calls"], 0)
            self.assertEqual(checked["links"][0]["path"], "")
            self.assertEqual(checked["links"][0]["branch"], first["trace"]["initial"]["head"])
            bad = deepcopy(checked)
            bad["links"][0]["price"]["weights"][0] += 1
            with self.assertRaisesRegex(Diagnostic, "/face-link/replay"):
                audit(spec, RAW, None, first, previous=bad)
        self.assertEqual(frozen, first)

    @skipUnless(os.environ.get("ORPROOF_P0033") and find_spec("z3"), "registered p0033 and Z3")
    def test_miplib_root_and_repaired_child(self):
        raw = registered(read_file(Path(os.environ["ORPROOF_P0033"])))[0]
        parent = branch_trial.register(raw, load(PILOT.with_name("p0033-map.json")), load(EX/"p0033-trial.json"))
        spec = face_trial.register(parent, raw)
        with TemporaryDirectory() as tmp:
            report = face_trial.run(spec, raw, None, Path(tmp)/"min.db", steps=4)
        with patch(SOLVER, side_effect=AssertionError):
            result = audit(spec, raw, None, report)
        root, left = result["links"]
        self.assertEqual((root["path"], left["path"]), ("", "L"))
        self.assertEqual((root["edit"]["column"], left["edit"]["column"]), (22, 17))
        self.assertEqual(left["branch"], report["trace"]["history"][2]["after"]["head"])
        self.assertIn("linked22", root["axioms"])
        self.assertIn("linked17", left["axioms"])
        self.assertNotEqual(root["price"]["weights"], left["price"]["weights"])
