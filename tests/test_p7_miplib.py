"""Development evidence must not silently lose cases or promote an arithmetic check."""
from copy import deepcopy
from fractions import Fraction
from itertools import product
import os
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless
from unittest.mock import patch

from core.math import load
from tests.p7 import miplib, miplib_index, sparse_rows as sparse

MODEL = b"""NAME sample-1
ROWS
 N cost
 E same
 L limit
 G floor
COLUMNS
    M 'MARKER' 'INTORG'
    x cost -1.2 same 2.35
    x limit -0.125 floor 0.10
    M 'MARKER' 'INTEND'
    y same 1.1 floor -0.5
RHS
    rhs same 0.75 cost -0.2
    rhs floor -0.001
BOUNDS
 UP bounds x 1
ENDATA
"""


class SparseTests(TestCase):
    def test_exact_row_signs_and_offset(self):
        columns, bounds, rows = sparse.read(MODEL)
        self.assertEqual(columns, {"x": (1, True), "y": (2, False)})
        self.assertEqual(bounds, {"x": ("UP", "1")})
        for key, (kind, terms) in rows.items():
            s, entries = sparse.scale(terms)
            for x, y in product(range(-3, 4), repeat=2):
                # Independent decimal expansion, coordinates x/3 and y/3.
                n = dict(cost=-1200*x+600, same=2350*x+1100*y-2250,
                         limit=-125*x, floor=100*x-500*y+3)[key]
                actual = sum(a*(3, x, y)[j] for j, _, _, a in entries)
                self.assertEqual(1000*actual, n*s)

    def test_exact_lean_and_bad_multiplier(self):
        proof = sparse.scale({0: Fraction(-1, 5), 3: Fraction(1, 3)})
        self.assertEqual(sparse.audit([proof])["checked_nonunit"], 1)
        s, terms = proof
        for invalid in [(s, [terms[0], (3, 1, 3, 6)]), (0, [(1, 1, 2, 0)]),
                        (-2, [(1, 1, 2, -1)]), (1, [(1, 0, 0, 0)])]:
            with self.subTest(invalid=invalid):
                with self.assertRaisesRegex(RuntimeError, "forbidden_axiom") as ctx:
                    sparse.audit([invalid])
                self.assertIn("is false", str(ctx.exception))
                self.assertIn("ORPROOF_FORBIDDEN sorryAx", str(ctx.exception))

    def test_no_unchecked_rounding_or_bound_defaults(self):
        for src, dst in [(b"2.35", b"2e-2"), (b"limit -0.125", b"same 1"),
                         (b"UP bounds x 1", b"UP bounds x 9"), (b" UP bounds x 1\n", b""),
                         (b"'INTEND'", b"'INTORG'"), (b"NAME", b"*SENSE MAX\nNAME"),
                         (b"rhs floor", b"other floor"), (b"ENDATA", b"ENDATA\nextra")]:
            with self.subTest(dst=dst), self.assertRaises(ValueError):
                sparse.read(MODEL.replace(src, dst))

    def test_dimension_mismatch(self):
        expected = dict(variables=2, binaries=1, integers=0, continuous=1, constraints=3, nonzeros=5)
        stats, proofs = sparse.profile(MODEL, expected)
        self.assertEqual((stats["max_scale"], len(proofs)), (1000, 4))
        with self.assertRaisesRegex(ValueError, "dimensions"):
            sparse.profile(MODEL, dict(expected, nonzeros=6))


class RegistrationTests(TestCase):
    def test_selection_stable_without_outcomes(self):
        selection = load(miplib_index.DATA/"selection.json")
        self.assertEqual(sum(s["total"] for s in selection["strata"].values()), 240)
        self.assertEqual(sum(s["within_dimensions"] for s in selection["strata"].values()), 4)
        with patch.object(miplib, "select", return_value=selection):
            pairs = miplib.inputs(None)
            self.assertEqual(len(pairs), 6)
        changed = deepcopy(selection)
        changed["strata"]["binary"]["sample"].pop()
        with patch.object(miplib, "select", return_value=changed), self.assertRaises(ValueError):
            miplib.inputs(None)

    def test_missing_and_corrupt_are_counted(self):
        selection = load(miplib_index.DATA/"selection.json")
        with TemporaryDirectory() as temp, patch.object(miplib, "select", return_value=selection):
            d = Path(temp)
            pairs = miplib.inputs(d)
            (d/pairs[0][1]["filename"]).write_bytes(b"not the registered archive")
            results, proofs = miplib.experiment(d, pairs)
            self.assertEqual([r["status"] for r in results], ["unavailable"]*6)
            self.assertEqual([r["reason"] for r in results], ["archive digest"]+["FileNotFoundError"]*5)
            self.assertFalse(proofs)

    def test_replay_full_report(self):
        original = dict(source="v1", results=[dict(status="rejected")], count=1)
        miplib.check_replay(original, deepcopy(original))
        for delta in [dict(source="v2"), dict(results=[]), dict(count=True),
                      dict(results=[dict(status="correspondence")])]:
            with self.assertRaisesRegex(ValueError, "replay"):
                miplib.check_replay(original, dict(original, **delta))

    @skipUnless(os.getenv("ORPROOF_MIPLIB_2017"), "requires pinned local benchmark files")
    def test_local_batch(self):
        d = Path(os.environ["ORPROOF_MIPLIB_2017"])
        pairs = miplib.inputs(d)
        results, proofs = miplib.experiment(d, pairs)
        self.assertEqual(len(results), 6)
        self.assertEqual([r["code"] for r in results], ["E_MPS"]*6)
        self.assertEqual([r["arithmetic"]["scaled_forms"] for r in results], [0, 0, 28, 25, 0, 0])
        self.assertEqual(sum(r["arithmetic"]["fractional_entries"] for r in results), 1576)
        self.assertEqual(len(proofs), 53)
        with TemporaryDirectory() as temp:
            copy = Path(temp)
            listing = (d/"benchmark-v2.test").read_bytes()
            (copy/"benchmark-v2.test").write_bytes(listing.split(b"\n", 1)[1])
            with self.assertRaisesRegex(ValueError, "version"):
                miplib.inputs(copy)
            (copy/"benchmark-v2.test").write_bytes(listing)
            table = (d/"tag.html").read_bytes()
            (copy/"tag.html").write_bytes(table.replace(b"gen-ip002", b"gen-ip054"))
            with self.assertRaisesRegex(ValueError, "membership"):
                miplib.inputs(copy)
