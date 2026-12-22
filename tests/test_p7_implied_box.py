"""Model-independent box and ray tests, plus a second raw-text relaxation on pinned data."""
from fractions import Fraction
import os
from pathlib import Path
from unittest import TestCase, skipUnless
from unittest.mock import patch

from core.math import load
from formal import kernel
from tests.p7 import implied_box as box
from tests.p7.miplib_index import DATA

RAW = b"""NAME bounds
ROWS
 N obj
 L cap
 G demand
COLUMNS
    x obj -1.5 cap 2
    x demand 1
    y obj 2.5 demand 1
RHS
    rhs cap 5.5 demand 1
    rhs obj -1.25
BOUNDS
 LI box x 0
 LI box y 0
ENDATA
"""
MODEL = box.project(RAW)
PROOF = dict(problem=MODEL.key, incumbent=[1, 0], weights=[2, 0], price=1, upper=[8, 1],
             ray=[0, 1], coordinate=1)


class BoxTests(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)

    def test_worse_points_can_escape(self):
        r = box.audit(MODEL, PROOF)
        self.assertEqual(r["cost"], [-1, 4])
        self.assertEqual(r["scope"], "no_worse_than_incumbent")
        self.assertEqual(r["unbounded_column"], 2)
        self.assertIn("sameOptima", r["axioms"])
        self.assertIn("finiteVector", r["axioms"])
        self.assertIn("finiteOptima", r["axioms"])
        self.assertNotIn("globalBox", r["axioms"])
        points = [(5-6*x+10*y, x, y) for x in range(10) for y in range(10)
                  if 4*x <= 11 and x+y >= 1]
        within = [p for p in points if p[1] <= 8 and p[2] <= 1]
        self.assertLess(len(within), len(points))
        self.assertEqual(min(points), min(within))
        self.assertEqual(min(within), (-7, 2, 0))

    def test_search_global_and_signed_equality(self):
        m = box.project(RAW.replace(b"G demand", b"E demand"))
        proof = box.search(m)
        self.assertEqual(proof["price"], 0)
        result = box.audit(m, proof)
        self.assertIn("globalBox", result["axioms"])
        self.assertNotIn("cutoffBox", result["axioms"])
        self.assertTrue(all(b >= 1 for b in result["upper"]))

    def test_lean_refuses_wrong_certificates(self):
        for delta in [dict(price=0), dict(upper=[1, 1]), dict(weights=[1, 0]),
                      dict(incumbent=[0, 0]), dict(ray=[1, 0], coordinate=0), dict(coordinate=0)]:
            with self.subTest(delta=delta):
                with self.assertRaisesRegex(RuntimeError, "forbidden_axiom") as ctx:
                    box.audit(MODEL, dict(PROOF, **delta))
                self.assertIn("is false", str(ctx.exception))

    def test_changed_unit_or_row_and_shape(self):
        for before, after in [(b"-1.25", b"0"), (b"L cap", b"G cap"), (b"5.5", b"5.55")]:
            with self.assertRaisesRegex(ValueError, "wrong problem"):
                box.emit(box.project(RAW.replace(before, after)), PROOF)
        for delta in [dict(price=True), dict(weights=[1]), dict(weights=[-1, 0]),
                      dict(ray=None), dict(upper=[8, "1"]), dict(scope="global")]:
            with self.subTest(delta=delta), self.assertRaises(ValueError):
                box.emit(MODEL, dict(PROOF, **delta))
        with self.assertRaisesRegex(ValueError, "nonnegative integer"):
            box.project(RAW.replace(b" LI box y 0\n", b""))

    def test_no_certificate_when_objective_descends_forever(self):
        m = box.project(RAW.replace(b"y obj 2.5", b"y obj -2.5"))
        with self.assertRaisesRegex(ValueError, "keep domain open"):
            box.search(m)


def independent_lp(raw, proof, receipt):
    """Read the sampled N/L single-pair layout directly. No scaled rows or weights."""
    import z3

    terms, rhs, variables, domains = {}, {}, {}, set()
    for line in raw.decode("ascii").splitlines():
        if not line or line.startswith("*"):
            continue
        if not line.startswith(" "):
            section = line.split()[0]
            continue
        parts = line.split()
        if section == "ROWS":
            kind, name = parts
            if kind == "N":
                objective = name
            elif kind != "L":
                raise AssertionError(kind)
            terms[name] = []
        elif section == "COLUMNS" and "'MARKER'" not in parts:
            col, row, val = parts
            j = variables.setdefault(col, len(variables))
            terms[row].append((j, Fraction(val)))
        elif section == "RHS":
            _, row, val = parts
            rhs[row] = Fraction(val)
        elif section == "BOUNDS":
            kind, _, col, value = parts
            if (kind, value) != ("LI", "0"):
                raise AssertionError(parts)
            domains.add(col)
    if domains != set(variables):
        raise AssertionError("column domain")
    xs = [z3.Real(f"coordinate_{j}") for j in range(len(variables))]
    lp = z3.SolverFor("QF_LRA")
    lp.set("arith.solver", 2)
    lp.set(timeout=15000)
    lp.add([x >= 0 for x in xs])
    cost = Fraction(*receipt["cost"])
    for key, entries in terms.items():
        bound = rhs.get(key, Fraction(0))
        value = sum(a*proof["incumbent"][j] for j, a in entries)-bound
        expr = z3.Sum([z3.RealVal(str(a))*xs[j] for j, a in entries])-z3.RealVal(str(bound))
        if key == objective:
            if value != cost:
                raise AssertionError("original cost")
            if receipt["scope"] == "no_worse_than_incumbent":
                lp.add(expr <= z3.RealVal(str(cost)))
        else:
            if value > 0 or (proof["ray"] and sum(a*proof["ray"][j] for j, a in entries) > 0):
                raise AssertionError("point or recession direction")
            lp.add(expr <= 0)
    if len(xs) != len(receipt["upper"]):
        raise AssertionError("omitted coordinate")
    # Check each disjunct separately while retaining the same rational relaxation.
    for j, (x, u) in enumerate(zip(xs, receipt["upper"])):
        lp.push()
        lp.add(x >= u+1)
        answer = lp.check()
        if answer == z3.unknown:
            raise AssertionError((j, lp.reason_unknown()))
        lp.pop()
        if answer == z3.sat:
            return "sat"
    return "unsat"


@skipUnless(os.getenv("ORPROOF_MIPLIB_2017"), "requires pinned local benchmark files")
class LocalReplay(TestCase):
    def test_lean_without_search_then_separate_lp(self):
        directory = Path(os.environ["ORPROOF_MIPLIB_2017"])
        proposals = load(DATA/"implied-box.json")
        with patch.object(box, "search", side_effect=AssertionError("solver called during replay")):
            report = box.run(directory, proposals)
        self.assertEqual(len(report["results"]), 2)
        with self.assertRaisesRegex(ValueError, "incomplete batch"):
            box.run(directory, {})
        for row, entry in box.inputs(directory):
            name = row["name"]
            if name in proposals:
                r = report["results"][name]
                raw = box.unpack(directory, entry)
                self.assertEqual(independent_lp(raw, proposals[name], r), "unsat")
                # The independent relaxation must detect exclusion of a known feasible point.
                self.assertEqual(independent_lp(raw, proposals[name], dict(r, upper=[-1]*row["variables"])),
                                 "sat")
