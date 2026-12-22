"""Bind the independent MPS reading even when a host projection is re-keyed."""
from dataclasses import replace
from fractions import Fraction
import json
import os
from pathlib import Path
from unittest import TestCase, skipUnless

from formal import kernel
from frontends.mps import registered
from tests.p7 import implied_box as box
from tests.test_p7_implied_box import MODEL, PROOF, RAW

BINARY = b"""NAME unit-test
ROWS
 N expense
 E pick
 G lower
 L upper
COLUMNS
    m 'MARKER' 'INTORG'
    left expense -0.10 pick 1
    left lower 2 upper 0.0
    right expense 0.300 pick 1
    right lower 2 upper 1
    m 'MARKER' 'INTEND'
RHS
    v pick 1 lower 2
    v upper 1 expense -0.125
BOUNDS
 UP b left 1
 UP b right 1
ENDATA
"""


def unit_proof(p, point):
    # An all-ones combination of the explicit binary caps covers the whole domain.
    return dict(problem=p.key, incumbent=point, weights=[0]*(len(p.rows)-p.n)+[1]*p.n,
                price=0, upper=[p.n]*p.n, ray=None, coordinate=None)


class SparseInputTests(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)

    def test_named_integer_and_equation(self):
        raw = BINARY.replace(b"\n", b"\r\n")
        p = box.project(raw)
        r = box.audit(p, unit_proof(p, [1, 0]))
        self.assertEqual(Fraction(*r["cost"]), Fraction(1, 40))
        self.assertTrue({"sameLayout", "sameProjection", "sameDomain", "sourceBox",
                         "originalPoint", "originalValue", "originalOptima"} <= r["axioms"].keys())
        self.assertNotIn("sourceRay", r["axioms"])
        self.assertEqual(r["scope"], "all_feasible")

    def test_wrong_projection_even_with_rebound_source_and_proposal(self):
        # Leave every numeric term used by the old proofs untouched. The key now
        # agrees with these bytes, so only the independent source check can fail.
        for before, after, reason in [
                (b"y obj 2.5", b"y obj 2.51", "lower original = model"),
                (b"-1.25", b"1.25", "lower original = model"),
                (b"cap 5.5", b"cap 5.6", "lower original = model"),
                (b"G demand", b"E demand", "layout original"),
                (b"demand", b"renamed", "layout original"),
                (b"LI box y 0", b"UP box y 1", "invalid sparse MPS")]:
            wrong = replace(MODEL, raw=RAW.replace(before, after))
            proof = dict(PROOF, problem=wrong.key)
            with self.subTest(after=after), self.assertRaisesRegex(RuntimeError, reason):
                box.audit(wrong, proof)

    def test_order_and_missing_constraint(self):
        p = box.project(BINARY)
        # Renaming two labels cannot change the numeric objective or feasibility.
        rename = BINARY.replace(b"left", b"temp").replace(b"right", b"left").replace(b"temp", b"right")
        for wrong, reason in [(replace(p, raw=rename), "layout original"),
                              (replace(p, rows=p.rows[1:]), "lower original = model")]:
            with self.subTest(reason=reason), self.assertRaisesRegex(RuntimeError, reason):
                box.audit(wrong, unit_proof(wrong, [1, 0]))

    def test_lean_decoder_rejects_ambiguous_documents_directly(self):
        # Exercise the reader without passing through the Python MPS parser.
        corrupt = [(b"NAME", b"*OBJSENSE MAX\nNAME"), (b"ROWS", b"OBJSENSE\n MAX\nROWS"),
                   (b"E pick", b"R pick"), (b"0.300", b"3e-1"), (b"-0.10", b".1"),
                   (b"upper 0.0", b"pick 0"), (b"pick 1 lower", b"missing 1 lower"),
                   (b"v upper", b"v2 upper"), (b"upper 1 expense", b"pick 1 expense"),
                   (b"UP b right 1", b"UP b right 0"), (b"UP b right 1", b"UP b left 1"),
                   (b" UP b right 1\n", b""), (b"UP b right", b"UP b2 right"),
                   (b"'INTEND'", b"'INTORG'"), (b"ENDATA", b"ENDATA\n L new")]
        def literal(raw):
            return json.dumps(raw.decode("ascii"))
        guards = [f"#guard (ORProof.SparseInput.decode {literal(BINARY)}).toOption.isSome"]
        for old, new in corrupt:
            self.assertIn(old, BINARY)
            guards.append(f"#guard (ORProof.SparseInput.decode {literal(BINARY.replace(old,new))}).toOption.isNone")
        libs = [(box.ROOT/f"library/p7/{name}.lean").read_text(encoding="utf8") for name in box.LIBS]
        name = "ORProof.SparseInput.correspondence"
        body = "\n".join(["import Lean", *libs, *guards, f"run_cmd ORProof.audit `{name}"])
        status, _, log = kernel.audited_module(kernel.ROOT, body, [name])
        self.assertEqual(status, "accepted", log[:800])

    @skipUnless(os.getenv("ORPROOF_P0033"), "requires local p0033")
    def test_preexisting_control_on_same_proof(self):
        raw, entry = registered(Path(os.environ["ORPROOF_P0033"]).read_bytes())
        p = box.project(raw)
        r = box.audit(p, unit_proof(p, entry["witness"]["point"]))
        self.assertEqual(r["cost"], [entry["witness"]["value"], 1])
        self.assertEqual(r["scope"], "all_feasible")
        self.assertIn("originalOptima", r["axioms"])
