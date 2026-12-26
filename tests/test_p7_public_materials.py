"""Material availability is distinct from solving or replaying the public tasks."""
import os
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless
from unittest.mock import patch

from benchmarks.miplib import llm4mip as public, sparse_rows
from tests.test_p7_miplib import MODEL


class PublicMaterials(TestCase):
    def test_roster_keeps_missing_and_rejected(self):
        cases = public.registered()
        self.assertEqual(len(set(row["name"] for row in cases)),8)
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            first = cases[0]["name"]
            (root/(first+"-findings.tar.gz")).write_bytes(b"unknown")
            (root/(first+".mps.gz")).write_bytes(b"bad")
            report = public.inspect(root)
        self.assertEqual(report["registered"],8)
        self.assertEqual(report["totals"]["archive"],dict(rejected=1,missing=7))
        self.assertEqual(report["totals"]["model"],dict(rejected=1,missing=1,unregistered=6))
        self.assertTrue(all(row["proof"]=="open" for row in report["cases"]))
        self.assertEqual(report["independent_replays"],0)
        with patch.object(public,"load",return_value=dict(cases=cases[1:])):
            with self.assertRaisesRegex(ValueError,"registration drift"):
                public.registered()

    def test_lower_profile_is_opt_in_and_exact(self):
        raw = MODEL.replace(b"ENDATA",b" LO bounds y -11.25\nENDATA")
        with self.assertRaisesRegex(ValueError,"unsupported bound"):
            sparse_rows.read(raw)
        columns,bounds,rows = sparse_rows.read(raw,continuous_lower=True)
        self.assertEqual(bounds["y"],("LO","-11.25"))
        self.assertEqual(rows,sparse_rows.read(MODEL)[2])
        self.assertEqual(columns,sparse_rows.read(MODEL)[0])
        for bad in [raw.replace(b"-11.25",b"NaN"),raw.replace(b"UP bounds x 1",b"LO bounds x 1"),
                    raw.replace(b"ENDATA",b" LO bounds y 0\nENDATA")]:
            with self.assertRaises(ValueError):
                sparse_rows.read(bad,continuous_lower=True)

    @skipUnless(os.getenv("ORPROOF_LLM4MIP"),"requires locally registered public bundles")
    def test_local_materials(self):
        report = public.inspect(Path(os.environ["ORPROOF_LLM4MIP"]))
        self.assertEqual(report["totals"]["archive"],dict(matched=8))
        self.assertEqual(report["totals"]["model"],dict(profiled=2,unregistered=6))
        self.assertEqual([r["archive"]["lean_sources"] for r in report["cases"]],[0]*8)
        dfn,sudost = report["cases"][:2]
        self.assertEqual(dfn["model"]["continuous_lower"],{})
        self.assertEqual(sudost["model"]["continuous_lower"],{"11":240})
        for row in (dfn,sudost):
            self.assertEqual(row["model"]["translation"],"unverified")
        self.assertEqual(report["acceptance"],"open")
