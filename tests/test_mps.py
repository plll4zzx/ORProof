"""Offline MPS conformance and opt-in replay of pinned external bytes."""
from contextlib import redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
from unittest import TestCase, skipUnless

from core.math import Diagnostic
from core.mps import parse, translate
from core.semantics import lower, lower_witness, reify
from formal import kernel
from formal.mps import certify, generate
from frontends.mps import main, registered

RAW = b"""* a comment, not an objective
NAME DEMO
OBJSENSE
 MAX
ROWS
 N cost
 G floor
 E total
 L redundant
COLUMNS
 mark0 'MARKER' 'INTORG'
 z cost 4 total 1
 z floor 1
 mark1 'MARKER' 'INTEND'
 a total 1 cost -2
RHS
 v total 2 cost -7
 v floor 1
BOUNDS
 LO b z -1
 UP b z 3
 BV b a
ENDATA
"""
POINT = dict(point=[2, 0], value=15)


def encode(data):
    return json.dumps(data, separators=(",", ":")).encode()


def alterations(raw):
    data = parse(raw)
    yield dict(data, direction="minimize" if data["direction"] == "maximize" else "maximize")
    yield dict(data, constant=data["constant"]+1)
    data["variables"][0]["hi"] += 1
    yield data
    data = parse(raw)
    data["objective"][-1] += 1
    yield data
    data = parse(raw)
    data["scenarios"][0]["rows"][0]["coefficients"][-1] += 1
    yield data
    data = parse(raw)
    data["scenarios"][0]["rows"].pop()
    yield data


class ImportTests(TestCase):
    def test_signed_offset_and_equality(self):
        ir = translate(RAW)
        view = reify(ir)
        self.assertEqual(ir.order, ("z", "a"))
        self.assertEqual(view["objective"], [4, -2])
        self.assertEqual(view["constant"], 7)
        self.assertEqual(view["direction"], "maximize")
        self.assertEqual(view["variables"][0], dict(name="z", lo=-1, hi=3))
        rows = view["scenarios"][0]["rows"]
        self.assertEqual([r["rule"] for r in rows], ["floor", "total_le", "total_ge", "redundant"])
        self.assertEqual(rows[-1]["coefficients"], [0, 0])
        self.assertEqual(rows[-1]["rhs"], 0)
        self.assertFalse(ir.instance.evaluate(dict(z=2, a=1)).feasible)
        self.assertFalse(ir.instance.evaluate(dict(z=1, a=0)).feasible)
        self.assertEqual(ir.id, translate(RAW, encode(view)).id)

    def test_exact_projection_rejects_changes(self):
        for data in alterations(RAW):
            with self.assertRaisesRegex(Diagnostic, "E_CORRESPONDENCE"):
                translate(RAW, encode(data))

    def test_unsupported_or_ambiguous_records(self):
        for old, new in [
            (b"OBJSENSE\n MAX", b"*SENSE:Maximize"),
            (b"cost 4", b"cost 4.5"), (b"cost 4", b"cost 1e2"),
            (b"cost 4", b"cost 1000000000001"), (b"floor 1\n mark", b"cost 2\n mark"),
            (b" v floor", b" w floor"), (b" G floor", b" N floor"),
            (b"RHS\n", b"RANGES\n"), (b"INTEND", b"INTORG"),
            (b" MAX", b" MIN\n MAX"), (b"BV b a", b"UP b a 1"),
            (b"UP b z 3", b"UP b z -2"), (b"UP b z 3", b""),
            (b"BV b a", b"BV c a"), (b"ENDATA", b"ENDATA\nEXTRA"),
            (b" G floor", b" G total"), (b" L redundant", b" L total_le"),
            (b"z cost", b"z typo"), (b"ENDATA", b""), (b"BV b a", b"BV b a\n UP b a 2"),
            (b"LO b z", b"FR b z"), (b"ENDATA", b"\x00ENDATA")
        ]:
            self.assertIn(old, RAW)
            with self.subTest(change=new), self.assertRaises(Diagnostic):
                translate(RAW.replace(old, new))

    def test_witness_limit_does_not_relax_enumeration(self):
        data = parse(RAW.replace(b"z 3", b"z 1000000000"))
        lower_witness(encode(data))
        with self.assertRaises(Diagnostic):
            lower(encode(data))
        with self.assertRaises(Diagnostic):
            lower_witness(encode(dict(data, guarantee="optimal")))

    def test_bad_witness_or_unregistered_bytes(self):
        for w in (dict(POINT, value=14), dict(POINT, point=[1, 0]), dict(POINT, point=[2, False]),
                  dict(POINT, point=[1]), dict(POINT, point=[4, 0])):
            with self.assertRaises(Diagnostic):
                certify(RAW, witness=w)
        with self.assertRaises(Diagnostic):
            registered(b"not the registered archive")
        with redirect_stdout(StringIO()) as out:
            self.assertEqual(main(["missing", "--require-proved-translation"]), 1)
        self.assertIn("E_TRUST", out.getvalue())


class KernelTests(TestCase):
    def test_direct_point_and_replay(self):
        result = certify(RAW, witness=POINT)
        self.assertEqual(result["status"], "feasible_cost")
        self.assertEqual(result["trust"]["optimality"], "open")
        self.assertIn("feasibleCost", result["axioms"])
        self.assertEqual(result, certify(RAW, witness=POINT, replay=result))
        with self.assertRaisesRegex(Diagnostic, "/replay"):
            certify(b"* new header\n"+RAW, witness=POINT, replay=result)
        projected = certify(RAW.replace(b"\n", b"\r\n"))
        self.assertEqual(projected["status"], "correspondence")
        self.assertNotIn("feasibleCost", projected["axioms"])

    def test_lean_rejects_altered_projection(self):
        # Deliberately bypass the Python correspondence and witness checks.
        self.assertEqual(kernel.lake(kernel.ROOT, "build", "ORProof.Mps").returncode, 0)
        for data in alterations(RAW):
            source, names = generate(RAW, lower_witness(encode(data)))
            status, _, log = kernel.check_module(kernel.ROOT, source, names)
            self.assertNotEqual(status, "accepted")
            self.assertIn("decide", log)
        for witness in (dict(POINT, value=16), dict(point=[1, 0], value=11),
                        dict(point=[3, -1], value=21)):
            source, names = generate(RAW, translate(RAW), witness)
            status, _, log = kernel.check_module(kernel.ROOT, source, names)
            self.assertNotEqual(status, "accepted")
            self.assertIn("decide", log)

    @skipUnless(os.environ.get("ORPROOF_P0033"), "external p0033 archive not supplied")
    def test_registered_miplib(self):
        payload = Path(os.environ["ORPROOF_P0033"]).read_bytes()
        raw, entry = registered(payload)
        with self.assertRaises(Diagnostic):
            registered(payload+b" ")
        result = certify(raw, witness=entry["witness"])
        self.assertEqual(result["source"], entry["mps_sha256"])
        self.assertEqual(result["status"], "feasible_cost")
        self.assertEqual(result["witness"]["value"], 3089)
        for key, value in entry["expected"].items():
            self.assertEqual(result[key], value)
        for i, data in enumerate(alterations(raw)):
            with self.assertRaisesRegex(Diagnostic, "E_CORRESPONDENCE"):
                translate(raw, encode(data))
            if i in (0, 2):  # Change only direction or a bound, retaining the feasible point.
                source, names = generate(raw, lower_witness(encode(data)), entry["witness"])
                status, _, log = kernel.check_module(kernel.ROOT, source, names)
                self.assertNotEqual(status, "accepted")
                self.assertIn("decide", log)
