"""Candidate proposal never signs a result. Replay the exact bytes in Lean."""
import gzip
from hashlib import sha256
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless

from benchmarks.miplib.llm4mip import registered
from checks.freeze import ROOT
from core.math import load
from orproof.driver import study
from tests.p7.point_proposal import propose
from tests.test_p7_point_replay import MODEL


class Proposal(TestCase):
    def test_restricted_failure_and_grid_choice(self):
        raw = MODEL.replace("balance 3","balance 3.5").encode()
        hint = b"=obj= 999\nx 0.999999\n"
        self.assertIsNone(propose(raw,hint))
        point = propose(raw,hint,denominator=2)
        self.assertEqual(point,b"=obj= 2.625\nx 1\ny 2.5\n")
        for bad in (b"x 1\nx 0\n",b"unknown 1\n"):
            with self.assertRaises(ValueError):
                propose(raw,bad)
        with self.assertRaises(ValueError):
            propose(raw,hint,denominator=0)

    def test_opening_cutoff_and_equality(self):
        base = ROOT/"examples/p7/construction"
        program = base/"SupportRun.orp"
        with TemporaryDirectory() as tmp:
            p = Path(tmp)
            original = base/"opening.json"
            r = study(None,program.read_text(),p/"less",action="evaluate",entry=program,data_path=original)
            self.assertEqual(r.get("output"),dict(openingFloor=8122240),r.get("issue"))
            self.assertEqual(r["family"],"open")
            equal = p/"equal.json"
            equal.write_bytes(original.read_bytes().replace(b"7362379",b"8122240"))
            bad = study(None,program.read_text(),p/"tie",action="evaluate",entry=program,data_path=equal)
            self.assertEqual(bad["issue"].get("lemma"),"cheaper",bad["issue"])
            self.assertNotIn("output",bad)
            weak = program.read_text().replace("slack(xs,threshold()) == deficit() and ","",1)
            lost = study(None,weak,p/"weak",action="evaluate",entry=program,data_path=original)
            self.assertEqual(lost["issue"].get("lemma"),"survives",lost["issue"])
            self.assertNotIn("output",lost)

    @skipUnless(os.getenv("ORPROOF_LLM4MIP_POINTS"),"requires registered public model and hint")
    def test_reconstruct_and_replay(self):
        root = Path(os.environ["ORPROOF_LLM4MIP_POINTS"])
        case = registered()[0]
        name = case["name"]
        model = (root/(name+".mps.gz")).read_bytes()
        hint = (root/(name+".sol.gz")).read_bytes()
        self.assertEqual(sha256(model).hexdigest(),case["local_model"]["gzip_sha256"])
        self.assertEqual(sha256(hint).hexdigest(),
                         "eb1fa0b999eb9be56e7ba4e3862a8198120736dbfa2623ff886e6a5442425685")
        raw = gzip.decompress(model)
        candidate = propose(raw,gzip.decompress(hint))
        self.assertIsNotNone(candidate)
        with TemporaryDirectory() as tmp:
            p = Path(tmp)
            (p/"model.mps").write_bytes(raw)
            (p/"candidate.sol").write_bytes(candidate)
            data = load(ROOT/"examples/p7/construction/opening.json")
            result = subprocess.run(["lean","--run",str(ROOT/"library/p7/SparsePoint.lean"),
                                     "model.mps","candidate.sol","network",str(100),str(data["threshold"])],cwd=p,capture_output=True,
                                    encoding="utf8",timeout=180)
            self.assertEqual(result.returncode,0,result.stderr)
            self.assertIn(f"binary=2475 opened=9 scale=100 threshold={data['threshold']} "
                          f"deficit={data['deficit']}",result.stdout)
            self.assertIn(f"objective={data['budget']}/100",result.stdout)
            self.assertIn("point_checked rows=235 columns=3285 nonzeros=9855 "
                          "objective=7362379/100 optimality=open",result.stdout)
            self.assertIn("nodes=10 treeCosts=#["+", ".join(["7362379"]*10)+"]",result.stdout)
