"""Check the typed integer task independently of the proposed candidate."""
from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless
from unittest.mock import patch

from core.math import load
from core.semantics import lower_witness, reify
from formal import kernel
from tests.p7 import sparse_fixed as sf
from tests.p7 import implied_box as box
from tests.p7.miplib_index import DATA
from tests.test_p7_implied_box import MODEL, PROOF, RAW


class FixedTests(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)

    def test_export_and_enumerate(self):
        with TemporaryDirectory() as tmp, redirect_stdout(StringIO()):
            home = Path(tmp)
            src, proposal, receipt, task = [home/k for k in ("raw.mps", "proposal", "receipt", "task")]
            src.write_bytes(RAW)
            box.save(proposal, dict(model=PROOF))
            argv = ["--mps", src, "--replay", proposal]
            with patch.object(box, "search", side_effect=AssertionError("unexpected search")):
                sf.main(list(map(str, argv+["--export", task, "--save", receipt])))
            report = load(receipt)
            r = report["results"]["model"]
            self.assertEqual(kernel.digest(task.read_text(encoding="ascii")), r["exported"])
            self.assertTrue({"fixedToSource", "sameTerms", "sameFixed", "typedMeaning", "originalRows",
                             "originalCostAt", "chosenFeasible", "sourceRay"} <= r["axioms"].keys())
            ir = lower_witness(task.read_bytes())
            self.assertEqual(ir.id, r["task"])
            self.assertEqual(r["value"], [-1, 4])
            self.assertEqual(r["scale"], 4)
            self.assertEqual(r["scaled_value"], -1)
            attainable = []
            for x in range(9):
                for y in range(2):
                    answer = ir.instance.evaluate(dict(anchor=sf.RADIX, x1=x, x2=y))
                    self.assertEqual(answer.feasible, 2*x <= Fraction(11, 2) and x+y >= 1)
                    value = (5-6*x+10*y)/Fraction(4)
                    self.assertEqual(Fraction(answer.objective, r["scale"]), value)
                    if answer.feasible:
                        attainable.append(value)
            self.assertEqual(min(attainable), Fraction(-7, 4))
            with self.assertRaisesRegex(ValueError, "export changed"):
                sf.export(home/"altered", MODEL, PROOF, dict(r, exported="0"*64))
            self.assertFalse((home/"altered").exists())
            with self.assertRaises(FileExistsError):
                sf.export(task, MODEL, PROOF, r)

    def test_constants_beyond_literal_limit(self):
        for offset in (-2586691451800, 2586691451800):
            raw = RAW.replace(b"-1.25", str(-offset).encode())
            p = box.project(raw)
            # Changing the offset's denominator halves the objective scale.
            # Rebinding the old price alone must fail before it can certify a box.
            proof = dict(PROOF, problem=p.key)
            self.assertEqual((MODEL.cost[0], p.cost[0]), (4, 2))
            with self.assertRaisesRegex(RuntimeError, "aggregate sorryAx"):
                sf.audit(p, proof)
            proof["price"] = 2
            report = sf.audit(p, proof)
            self.assertEqual(Fraction(*report["value"]), offset-Fraction(3, 2))
            data = reify(sf.compile_task(p, proof))
            self.assertEqual(data["constant"]+sf.RADIX*data["objective"][0], offset*2)
            self.assertLessEqual(abs(data["objective"][0]), 10**12)

    def test_cannot_weaken_task_without_changing_witness(self):
        # The incumbent has x2 = 0. Checking its cost cannot detect any of these edits.
        for which in ("anchor", "upper", "coefficient", "direction"):
            task = reify(sf.compile_task(MODEL, PROOF))
            if which == "anchor":
                task["variables"][0]["lo"] -= 1
            elif which == "upper":
                task["variables"][2]["hi"] += 1
            elif which == "direction":
                task["direction"] = "maximize"
            else:
                task["objective"][2] += 1
            wrong = lower_witness(json.dumps(task).encode())
            with self.subTest(which=which), patch.object(sf, "compile_task", return_value=wrong):
                with self.assertRaisesRegex(RuntimeError, "is false") as ctx:
                    sf.audit(MODEL, PROOF)
                self.assertIn("fixed = task", str(ctx.exception))

    def test_typed_extraction_must_match(self):
        ir = sf.compile_task(MODEL, PROOF)
        wrong = json.loads(sf._typed(ir))
        wrong["rows"][0][0][0]["columns"][2][0] = 17
        with patch.object(sf, "_typed", return_value=json.dumps(wrong)):
            with self.assertRaisesRegex(RuntimeError, "is false") as ctx:
                sf.audit(MODEL, PROOF)
            self.assertIn("arithmetic = ORProof.Semantics.syntaxOf", str(ctx.exception))

    @skipUnless(os.getenv("ORPROOF_MIPLIB_2017"), "requires pinned benchmark files")
    def test_registered_inputs_without_search(self):
        cases, rejected = sf.batch(Path(os.environ["ORPROOF_MIPLIB_2017"]))
        proposals = load(DATA/"implied-box.json")
        with patch.object(box, "search", side_effect=AssertionError("unexpected search")):
            r = sf.run(cases, proposals, rejected=rejected)
        self.assertEqual(r["selected"], 6)
        self.assertCountEqual([v["reason"] for v in r["unsupported"].values()],
                              ["64 KiB ASCII MPS"]*3+["requires nonnegative integer columns"])
        self.assertFalse(cases.keys() & rejected.keys())
        with self.assertRaisesRegex(ValueError, "proposal coverage"):
            sf.run(cases, {}, rejected=rejected)
        self.assertEqual(len(r["results"]), 2)
        self.assertEqual(sum(abs(a) > 10**12 for p in cases.values() for _, terms in p.rows
                             for j, _, _, a in terms if j == 0), 19)
        for name, result in r["results"].items():
            self.assertIn("fixedToSource", result["axioms"])
            self.assertEqual(Fraction(result["scaled_value"], result["scale"]), Fraction(*result["value"]))
            self.assertEqual(result["source"], cases[name].source)
            self.assertEqual(result["task"], sf.compile_task(cases[name], proposals[name]).id)
